// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Normalized points in PG(3,2^q), with polynomial multiplication modulo X^2+X+1
// or X^4+X+1. The Python verifier instead partitions all nonzero vectors into orbits.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
using Row = std::array<Word,25>;

struct Basis {
    std::array<Row,1600> rows{};
    unsigned rank = 0;
    void add(Row row) {
        for (int i=24; i>=0; --i) {
            while (row[i]) {
                unsigned p=64*i+63-std::countl_zero(row[i]);
                if (!rows[p][i]) {
                    rows[p]=row;
                    ++rank;
                    return;
                }
                for (int k=0;k<=i;++k) row[k]^=rows[p][k];
            }
        }
    }
};

unsigned multiply(unsigned a, unsigned b, unsigned degree) {
    unsigned polynomial=degree==2 ? 7u : 19u;
    unsigned value=0;
    for (unsigned bit=0;bit<degree;++bit)
        if ((b>>bit)&1) value^=a<<bit;
    for (int bit=2*degree-2;bit>=int(degree);--bit)
        if ((value>>bit)&1) value^=polynomial<<(bit-degree);
    return value;
}

unsigned scale(unsigned point, unsigned scalar, unsigned degree) {
    unsigned result=0, mask=(1u<<degree)-1;
    for (unsigned j=0;j<4;++j)
        result |= multiply((point>>(degree*j))&mask, scalar, degree)<<(degree*j);
    return result;
}

int main(int argc, char** argv) {
    if (argc!=4) return 2;
    int n=std::stoi(argv[1]);
    unsigned q=std::stoul(argv[2]);
    if (!((n==34 && q==2)||(n==30 && q==4))) return 2;
    std::ifstream file(argv[3],std::ios::binary);
    if (!file) return 3;
    std::map<Word,Row> table;
    Word mask=0;
    Row data;
    while (file.read(reinterpret_cast<char*>(&mask), n>32?8:4)) {
        if (mask >= (Word(1)<<n) || std::popcount(mask)<n-3 ||
            !file.read(reinterpret_cast<char*>(data.data()),sizeof(data)) ||
            !table.emplace(mask,data).second) return 3;
    }
    if (!file.eof() || file.gcount()!=0 ||
        table.size()!=std::size_t(1+n+n*(n-1)/2+n*(n-1)*(n-2)/6)) return 3;
    Basis high;
    std::vector<std::array<Row,16>> faces;
    for (const auto& [s,row]:table) {
        if (std::popcount(s)>=n-2) high.add(row);
        if (std::popcount(s)!=n-2) continue;
        auto &directions=faces.emplace_back();
        for (unsigned i=0;i<4*q;++i)
            if ((s>>i)&1) directions[i]=table.at(s^(Word(1)<<i));
    }
    unsigned count=0, minRank=1600;
    const unsigned fieldSize=1u<<q;
    // The highest nonzero field coordinate is one; all coordinates below it are free.
    for (unsigned pivot=0;pivot<4;++pivot) {
        unsigned first=1u<<(q*pivot);
        for (unsigned point=first;point<2*first;++point) {
            Basis basis=high;
            for (unsigned b=0;b<q && basis.rank<1600;++b) {
                unsigned form=scale(point,1u<<b,q);
                for (const auto& directions:faces) {
                    Row combined{};
                    for (unsigned bits=form;bits;bits&=bits-1) {
                        const auto& row=directions[std::countr_zero(bits)];
                        for (unsigned k=0;k<25;++k) combined[k]^=row[k];
                    }
                    basis.add(combined);
                    if (basis.rank==1600) break;
                }
            }
            if (basis.rank!=1600) {
                std::cerr<<"deficient normalized point "<<point<<" rank "<<basis.rank<<"\n";
                return 4;
            }
            minRank=std::min(minRank,basis.rank);
            ++count;
        }
    }
    if (count!=((1u<<(4*q))-1)/(fieldSize-1)) return 4;
    std::cout<<n<<" axes, "<<count<<" normalized field points, minimum rank "<<minRank<<"\n";
}
