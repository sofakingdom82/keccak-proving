// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Build with C++20 and GNU Nettle. The complete reference permutation is
// supplied by Nettle, independently of the round evaluator below.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <vector>
extern "C" void nettle_sha3_permute(void *);
using Word = std::uint64_t;
using State = std::array<Word, 25>;
constexpr int tags = 256;
constexpr int message_bits = 504;
using Family = std::array<State, tags>;
constexpr std::array<int, 25> rho = {0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
constexpr std::array<Word, 24> rc = {
    0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,
    0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
    0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
void add(State& dst, const State& src) {
    for (int lane = 0; lane < 25; ++lane) dst[lane] ^= src[lane];
}
State round_step(const State& input, int index) {
    State rotated{}, out{};
    std::array<Word, 5> parity{};
    for (int i = 0; i < 25; ++i) parity[i % 5] ^= input[i];
    for (int i = 0; i < 25; ++i) {
        int x = i % 5, y = i / 5;
        Word theta = input[i] ^ parity[(x + 4) % 5] ^ std::rotl(parity[(x + 1) % 5], 1);
        rotated[y + 5 * ((2*x + 3*y) % 5)] = std::rotl(theta, rho[i]);
    }
    for (int i = 0; i < 25; ++i) {
        int x = i % 5, start = i - x;
        out[i] = rotated[i] ^ ((~rotated[start + (x + 1) % 5]) & rotated[start + (x + 2) % 5]);
    }
    out[0] ^= rc[index];
    return out;
}
Family codewords(const State& message) {
    Family states{};
    for (int tag = 0; tag < tags; ++tag) {
        states[tag] = message;
        states[tag][7] |= Word(tag) << 56;
        states[tag][8] = 1;
        states[tag][16] = Word(1) << 63;
    }
    return states;
}
// On a Boolean cube over GF(2) the same transform converts values into
// square-free monomial coefficients and coefficients back into values.
void transform(Family& values) {
    for (int bit = 1; bit < tags; bit *= 2)
        for (int tag = 0; tag < tags; ++tag)
            if (tag & bit) add(values[tag], values[tag ^ bit]);
}
constexpr std::array<int, 3> radii = {0, 2, 6};
struct Coefficients {
    std::array<std::array<std::vector<State>, tags>, 3> affine;
    Coefficients() {
        for (int r = 0; r < 3; ++r)
            for (int t = 0; t < tags; ++t)
                if (std::popcount(unsigned(t)) > radii[r]) affine[r][t].resize(message_bits + 1);
        // A high coefficient is affine in the 504 common message bits.
        // Its values at zero and the 504 coordinate vectors determine it.
        for (int basis = 0; basis <= message_bits; ++basis) {
            State message{};
            if (basis) message[(basis-1)/64] = Word(1) << ((basis-1)%64);
            Family states = codewords(message);
            for (int r = 0; r < 3; ++r) {
                for (State& state : states) state = round_step(state, r);
                Family delta = states;
                transform(delta);
                for (int t = 0; t < tags; ++t) {
                    auto& coefficients = affine[r][t];
                    if (coefficients.empty()) continue;
                    coefficients[basis] = delta[t];
                    if (basis) add(coefficients[basis], coefficients[0]);
                }
            }
        }
    }
    State evaluate(int r, int t, const State& message) const {
        const auto& coefficients = affine[r][t];
        State out = coefficients[0];
        for (int i = 0; i < message_bits; ++i)
            if ((message[i/64] >> (i%64)) & 1) add(out, coefficients[i+1]);
        return out;
    }
};
Family batched(const State& message, const Coefficients& bank, unsigned& round_calls) {
    Family states = codewords(message);
    for (int r = 0; r < 3; ++r) {
        Family coefficients{};
        for (int t = 0; t < tags; ++t) {
            if (std::popcount(unsigned(t)) <= radii[r]) {
                coefficients[t] = round_step(states[t], r);
                ++round_calls;
            }
        }
        transform(coefficients);
        for (int t = 0; t < tags; ++t)
            if (std::popcount(unsigned(t)) > radii[r]) coefficients[t] = bank.evaluate(r, t, message);
        transform(coefficients);
        states = coefficients;
    }
    for (int r = 3; r < 24; ++r)
        for (State& state : states) {
            state = round_step(state, r);
            ++round_calls;
        }
    return states;
}
int main() {
    Coefficients bank;
    std::mt19937_64 random(20261211);
    constexpr int trials = 32;
    for (int trial = 0; trial < trials; ++trial) {
        State message{};
        for (int i = 0; i < 8; ++i)
            message[i] = trial == 0 ? 0 : (trial == 1 ? ~Word(0) : random());
        message[7] &= (Word(1) << 56) - 1;
        Family reference = codewords(message);
        for (State& state : reference) nettle_sha3_permute(state.data());
        unsigned calls = 0;
        Family result = batched(message, bank, calls);
        if (result != reference || calls != 5661) throw std::runtime_error("joint circuit mismatch");
    }
    std::printf("%d prefixes, %d full states, %d verified 64-bit lanes; 5661 nonlinear round evaluations per batch\n",
                trials, trials * tags, trials * tags * 25);
}
