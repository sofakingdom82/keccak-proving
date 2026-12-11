// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Build with C++20 and GNU Nettle. The complete reference permutation is
// supplied by Nettle, independently of the round evaluator below.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <string>
#include <random>
#include <stdexcept>
#include <string_view>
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
State linear(const State& input) {
    State rotated{};
    std::array<Word, 5> parity{};
    for (int i = 0; i < 25; ++i) parity[i % 5] ^= input[i];
    for (int i = 0; i < 25; ++i) {
        int x = i % 5, y = i / 5;
        Word theta = input[i] ^ parity[(x + 4) % 5] ^ std::rotl(parity[(x + 1) % 5], 1);
        rotated[y + 5 * ((2*x + 3*y) % 5)] = std::rotl(theta, rho[i]);
    }
    return rotated;
}
State finish(const State& rotated, int index) {
    State out{};
    for (int i = 0; i < 25; ++i) {
        int x = i % 5, start = i - x;
        out[i] = rotated[i] ^ ((~rotated[start + (x + 1) % 5]) & rotated[start + (x + 2) % 5]);
    }
    out[0] ^= rc[index];
    return out;
}

// Final two rounds from ETHPQ PR 284 (instasamer), CC0-1.0 OR MIT OR Apache-2.0.
// These 24 products recover five diagonal words and all five column parities.
constexpr std::array<std::uint32_t,24> left_masks = {
    0x10850, 0x430, 0x1008, 0x4210, 0x10, 0x20008, 0x11090, 0x118d0, 0x18871, 0x8, 0x8c42, 0x200, 0x40000, 0x4630, 0x843, 0x200000, 0x400000, 0x800000, 0x1000000, 0x2, 0x80, 0x2000, 0x80000, 0x100000
};
constexpr std::array<std::uint32_t,24> right_masks = {
    0x20040, 0x20031, 0x2008, 0x20621, 0x20000, 0x40010, 0x21840, 0x21800, 0x20441, 0x43014, 0x30441, 0x40100, 0xa0208, 0x20221, 0x30440, 0x400000, 0x800000, 0x1000000, 0x100000, 0x4, 0x100, 0x4000, 0x8000, 0x200000
};
constexpr std::array<std::uint32_t,5> diagonal_input = {
    0x5, 0x140, 0x5000, 0x48000, 0x1200000
};
constexpr std::array<std::uint32_t,5> diagonal_gate = {
    0x80000, 0x100000, 0x200000, 0x400000, 0x800000
};
constexpr std::array<std::uint32_t,5> column_input = {
    0x529ce5, 0xa52942, 0x14a5294, 0x94a539, 0x1294e63
};
constexpr std::array<std::uint32_t,5> column_gate = {
    0x880d1, 0x110234, 0x221830, 0x44201a, 0x804513
};

template<std::size_t N>
Word selected(const std::array<Word,N>& lanes, std::uint32_t mask) {
    Word value=0;
    while (mask) {
        value ^= lanes[std::countr_zero(mask)];
        mask &= mask-1;
    }
    return value;
}
using Digest = std::array<Word,4>;
Digest digest_tail(const State& state) {
    const State pre=linear(state);
    std::array<Word,24> gates{};
    for (unsigned g=0;g<gates.size();++g)
        gates[g]=selected(pre,left_masks[g]) & selected(pre,right_masks[g]);
    std::array<Word,5> diagonal{}, parity{}, last{};
    for (unsigned i=0;i<5;++i) {
        diagonal[i]=selected(pre,diagonal_input[i]) ^ selected(gates,diagonal_gate[i]);
        parity[i]=selected(pre,column_input[i]) ^ selected(gates,column_gate[i]);
    }
    diagonal[0] ^= rc[22];
    parity[0] ^= rc[22];
    for (unsigned i=0;i<5;++i) {
        Word theta=diagonal[i] ^ parity[(i+4)%5] ^ std::rotl(parity[(i+1)%5],1);
        last[i]=std::rotl(theta,rho[6*i]);
    }
    Digest digest{};
    for (unsigned i=0;i<4;++i)
        digest[i]=last[i] ^ ((~last[(i+1)%5]) & last[(i+2)%5]);
    digest[0] ^= rc[23];
    return digest;
}

Family codewords(const State& message, unsigned byte, bool padded) {
    Family states{};
    for (unsigned tag = 0; tag < tags; ++tag) {
        states[tag]=message;
        states[tag][byte/8] ^= Word(tag) << (8*(byte%8));
        if (padded) {
            states[tag][8]=1;
            states[tag][16]=Word(1)<<63;
        }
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

using Plan = std::array<Family,3>;
struct Compiled {
    Plan masks{};
    std::array<Family,3> public_pre{};
    std::array<Family,3> public_post{};
    unsigned gates=0;
    Compiled(const char* path, unsigned byte, bool padded) {
        std::FILE* p = std::fopen(path,"rb");
        if (!p) throw std::runtime_error("missing plan");
        for (auto& round : masks) for (auto& state : round) for (Word& w : state) {
            unsigned char bytes[8];
            if (std::fread(bytes,1,8,p)!=8) throw std::runtime_error("short plan");
            for (int i=0; i<8; ++i) w |= Word(bytes[i]) << (8*i);
            gates += std::popcount(w);
        }
        if (std::fgetc(p)!=EOF) throw std::runtime_error("trailing plan bytes");
        std::fclose(p);
        Family baseline=codewords({},byte,padded);
        for (int r=0;r<3;++r) for (int t=0;t<tags;++t) {
            public_pre[r][t]=linear(baseline[t]);
            baseline[t]=finish(public_pre[r][t],r);
            public_post[r][t]=baseline[t];
        }
    }
    void stage(Family& states, int r) const {
        Family corrections{}, coefficients{};
        for (int t=0;t<tags;++t) {
            State delta=linear(states[t]);
            const State& base=public_pre[r][t];
            add(delta,base);
            corrections[t]=public_post[r][t];
            for (int i=0;i<25;++i) {
                int x=i%5, b=i-x+(x+1)%5,c=i-x+(x+2)%5;
                corrections[t][i] ^= delta[i] ^ ((~base[b]) & delta[c]) ^ (base[c] & delta[b]);
                // This is a fixed mask. Only these bit positions require an AND in the circuit.
                coefficients[t][i]=(delta[b]&delta[c]) & masks[r][t][i];
            }
            // In ascending mask order every strict submask already stores its coefficient.
            if (t) {
                int u=(t-1)&t;
                for (;;) {
                    add(coefficients[t],coefficients[u]);
                    if (!u) break;
                    u=(u-1)&t;
                }
                for (int lane=0;lane<25;++lane) coefficients[t][lane] &= masks[r][t][lane];
            }
        }
        transform(coefficients);
        for (int t=0;t<tags;++t) {
            states[t]=corrections[t];
            add(states[t],coefficients[t]);
        }
    }
};
template<std::size_t N>
void write_words(std::ostream& out, const std::array<Word,N>& state, unsigned lanes) {
    for (unsigned lane=0; lane<lanes; ++lane)
        for (unsigned byte=0; byte<8; ++byte)
            out.put(static_cast<char>((state[lane] >> (8*byte)) & 255));
}
int main(int argc,char** argv) {
    bool general = argc==4 && std::string_view(argv[3])=="general";
    bool export_digests = argc==5 && std::string_view(argv[3])=="digests";
    if (argc!=3 && !general && !export_digests) return 2;
    bool padded=!general;
    std::ofstream digest_records;
    if (export_digests) {
        digest_records.exceptions(std::ios::failbit | std::ios::badbit);
        digest_records.open(argv[4], std::ios::binary | std::ios::trunc);
    }
    unsigned byte=std::stoul(argv[1]);
    if (byte>=64) return 3;
    const Compiled circuit(argv[2],byte,padded);
    std::mt19937_64 random(18831+byte);
    constexpr int trials=12;
    for (int match=0;match<trials;++match) {
        State message{};
        for (int i=0;i<(padded?8:25);++i) message[i]=match==0?0:(match==1?~Word(0):random());
        if (padded) message[byte/8] &= ~(Word(255)<<(8*(byte%8)));
        Family states=codewords(message,byte,padded);
        Family reference=states;
        for (int r=0;r<3;++r) {
            circuit.stage(states,r);
            for (int t=0;t<tags;++t) reference[t]=finish(linear(reference[t]),r);
            if (states!=reference) throw std::runtime_error("wrong intermediate state");
        }
        std::array<Digest,tags> optimized{};
        for (int t=0;t<tags;++t) {
            for (int r=3;r<22;++r) states[t]=finish(linear(states[t]),r);
            optimized[t]=digest_tail(states[t]);
            for (int r=22;r<24;++r) states[t]=finish(linear(states[t]),r);
        }
        reference=codewords(message,byte,padded);
        for (auto& s:reference) nettle_sha3_permute(s.data());
        if (states!=reference) throw std::runtime_error("full permutation mismatch");
        for (int t=0;t<tags;++t)
            for (unsigned lane=0;lane<4;++lane)
                if (optimized[t][lane]!=reference[t][lane]) throw std::runtime_error("optimized digest mismatch");
        if (export_digests) {
            const Family inputs=codewords(message,byte,true);
            for (int t=0; t<tags; ++t) {
                write_words(digest_records, inputs[t], 8);
                write_words(digest_records, optimized[t], 4);
            }
        }
    }
    if (export_digests) digest_records.close();
    std::printf("byte %u, %d matched states and digests, %u full-state ANDs, %u digest ANDs\n",
                byte,trials*tags,circuit.gates+21*1600*tags,circuit.gates+(19*1600+1792)*tags);
}
