// Enumerate four-dimensional F4 subspaces of F128[omega] up to multiplication
// by a nonzero field element. Compile with a C++20 compiler.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <utility>
#include <vector>

using Basis = std::array<int, 4>;
using Table = std::array<std::uint64_t, 4>;

// A field element a + b * omega occupies two seven-bit words.
struct Fields {
    int multiplication[128][128]{};
    int inverse[16384]{};

    Fields() {
        for (int left = 0; left < 128; ++left) {
            for (int right = 0; right < 128; ++right) {
                int a = left, b = right, result = 0;
                while (b) {
                    if (b & 1) result ^= a;
                    b >>= 1;
                    a <<= 1;
                    if (a & 128) a ^= 0x83;  // X^7 + X + 1
                }
                multiplication[left][right] = result;
            }
        }
        for (int z = 1; z < 16384; ++z) {
            int n = norm(z);
            int factor = 1;
            while (factor < 128 && multiplication[n][factor] != 1) ++factor;
            if (factor == 128) throw std::logic_error("nonzero norm has no inverse");
            inverse[z] = multiply(z ^ (z >> 7), factor);
            if (multiply(z, inverse[z]) != 1) throw std::logic_error("incorrect inverse");
        }
    }

    int norm(int z) const {
        int a = z & 127, b = z >> 7;
        return multiplication[a][a] ^ multiplication[a][b] ^ multiplication[b][b];
    }

    int multiply(int left, int right) const {
        int a = left & 127, b = left >> 7;
        int c = right & 127, d = right >> 7;
        int bd = multiplication[b][d];
        return (multiplication[a][c] ^ bd) |
               ((multiplication[a][d] ^ multiplication[b][c] ^ bd) << 7);
    }
};

int scale(int z, int scalar) {
    int omega_z = (z >> 7) | (((z & 127) ^ (z >> 7)) << 7);
    return ((scalar & 1) ? z : 0) ^ ((scalar & 2) ? omega_z : 0);
}

int digit(int z, int column) {
    return ((z >> column) & 1) | (((z >> (column + 7)) & 1) << 1);
}

std::uint64_t subspace_key(Basis rows) {
    int rank = 0;
    for (int column = 6; column >= 0; --column) {
        int pivot = rank;
        while (pivot < 4 && !digit(rows[pivot], column)) ++pivot;
        if (pivot == 4) continue;
        std::swap(rows[rank], rows[pivot]);
        int leading = digit(rows[rank], column);
        int inverse = leading == 1 ? 1 : 5 - leading;
        rows[rank] = scale(rows[rank], inverse);
        for (int i = 0; i < 4; ++i) {
            if (i != rank) rows[i] ^= scale(rows[rank], digit(rows[i], column));
        }
        ++rank;
    }
    if (rank != 4) throw std::logic_error("dependent input basis");
    std::uint64_t key = 0;
    for (int row : rows) key = (key << 14) | row;
    return key;
}

int evaluate(const Basis& basis, int coefficients) {
    int value = 0;
    for (int i = 0; i < 4; ++i) value ^= scale(basis[i], (coefficients >> (2 * i)) & 3);
    return value;
}

int dot_product(int form, int point) {
    int value = 0;
    for (int i = 0; i < 4; ++i) {
        int a = (form >> (2 * i)) & 3, b = (point >> (2 * i)) & 3;
        int embedded = (a & 1) | ((a >> 1) << 7);
        value ^= digit(scale(embedded, b), 0);
    }
    return value;
}

// The first nonzero F4 coordinate equals 1 for one vector on each line.
bool representative(int nonzero) {
    while ((nonzero & 3) == 0) nonzero >>= 2;
    return (nonzero & 3) == 1;
}

void mark(Table& table, unsigned point) {
    table[point / 64] |= std::uint64_t(1) << (point % 64);
}

class Survey {
    Fields field;
    std::array<Table, 256> indicators{};
    std::unordered_set<std::uint64_t> seen;
    std::array<int, 5> counts{};
    int visited = 0, orbits = 0;

    void examine(const Basis& basis) {
        ++visited;
        auto key = subspace_key(basis);
        if (seen.contains(key)) return;
        ++orbits;

        // Among scalar multiples of this subspace, record every one containing 1.
        std::array<int, 256> norms{};
        int new_keys = 0;
        for (int x = 0; x < 256; ++x) {
            int z = evaluate(basis, x);
            norms[x] = field.norm(z);
            if (x && representative(x)) {
                Basis scaled = basis;
                for (int& row : scaled) row = field.multiply(row, field.inverse[z]);
                new_keys += seen.insert(subspace_key(scaled)).second;
            }
        }
        if (new_keys != 85 || !seen.contains(key)) throw std::logic_error("unexpected scalar orbit");

        // All binary functionals on the seven-bit norm, checked on every input.
        std::vector<int> recoverable;
        for (int mask = 1; mask < 128; ++mask) {
            Table actual{};
            for (unsigned x = 0; x < 256; ++x) {
                if (std::popcount(unsigned(mask & norms[x])) % 2) mark(actual, x);
            }
            for (int v = 1; v < 256; ++v) {
                if (representative(v) && indicators[v] == actual) recoverable.push_back(v);
            }
        }

        int kernel_size = 0;
        for (int x = 0; x < 256; ++x) {
            if (std::all_of(recoverable.begin(), recoverable.end(), [x](int v) {
                    return dot_product(v, x) == 0;
                })) ++kernel_size;
        }
        int rank = 4;
        while (kernel_size > 1) {
            if (kernel_size % 4) throw std::logic_error("unexpected kernel size");
            kernel_size /= 4;
            --rank;
        }
        ++counts.at(rank);
    }

    void enumerate_with_pivots(int first, int second, int third) {
        std::array<int, 3> pivots{first, second, third};
        std::vector<std::pair<int, int>> slots;
        for (int row = 0; row < 3; ++row) {
            for (int col = 1; col < pivots[row]; ++col) {
                if (col != first && col != second && col != third) slots.emplace_back(row + 1, col);
            }
        }
        unsigned possibilities = 1u << (2 * slots.size());
        for (unsigned code = 0; code < possibilities; ++code) {
            Basis basis{1, 1 << first, 1 << second, 1 << third};
            unsigned digits = code;
            for (auto [row, col] : slots) {
                basis[row] ^= scale(1 << col, digits & 3);
                digits >>= 2;
            }
            examine(basis);
        }
    }

public:
    int run() {
        for (int v = 1; v < 256; ++v) {
            if (!representative(v)) continue;
            for (unsigned x = 0; x < 256; ++x) {
                if (dot_product(v, x)) mark(indicators[v], x);
            }
        }
        for (int i = 1; i <= 4; ++i)
            for (int j = i + 1; j <= 5; ++j)
                for (int k = j + 1; k <= 6; ++k)
                    enumerate_with_pivots(i, j, k);
        if (visited != int(seen.size()) || visited != 85 * orbits || visited != 376805)
            throw std::logic_error("incomplete subspace enumeration");
        std::cout << "Subspaces containing 1: " << visited << "\nScalar orbits: " << orbits << '\n';
        for (int i = 0; i <= 4; ++i) std::cout << "Coordinate rank " << i << ": " << counts[i] << '\n';
        return counts[4] ? 1 : 0;
    }
};

int main() { return Survey{}.run(); }
