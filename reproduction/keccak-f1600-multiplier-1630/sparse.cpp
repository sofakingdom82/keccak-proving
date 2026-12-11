// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
// Divide the affine cube into small truth tables. Merge exact coefficients
// while retaining only masks with at most three omitted axes.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>
#ifdef SYSTEM_NETTLE
extern "C" void nettle_sha3_permute(void *);
using Word=std::uint64_t;
using State=std::array<Word,25>;
#else
#include "permutation4.hpp"
#endif
using Index=std::uint64_t;
using Bank=std::vector<State>;
struct Layout {
    std::vector<Index> omissions;
    std::vector<unsigned> at_most_two;
};
std::vector<Layout> layouts(int axes) {
    std::vector<Layout> table(axes+1);
    table[0]={{0},{0}};
    for(int d=0;d<axes;++d) {
        auto &from=table[d], &to=table[d+1];
        to.omissions=from.omissions;
        for(auto i:from.at_most_two)to.omissions.push_back((Index(1)<<d)|from.omissions[i]);
        for(unsigned i=0;i<to.omissions.size();++i)
            if(std::popcount(to.omissions[i])<=2)to.at_most_two.push_back(i);
    }
    return table;
}
void evaluate(Index start,Bank &out) {
#ifdef SYSTEM_NETTLE
    for(Index j=0;j<out.size();++j) {
        State a{}; a[0]=start+j;a[1]=2;
        nettle_sha3_permute(a.data());
        out[j]=a;
    }
#else
    for(Index j=0;j<out.size();j+=4) {
        FourStates a{};a[0]=Four{start+j,start+j+1,start+j+2,start+j+3};a[1]=Four{2,2,2,2};
        permutation(a);
        for(int lane=0;lane<25;++lane)for(int x=0;x<4;++x)out[j+x][lane]=a[lane][x];
    }
#endif
}
void check_reference() {
#ifdef SYSTEM_NETTLE
    State zero{};
    nettle_sha3_permute(zero.data());
    if(zero[0]!=0xf1258f7940e1dde7ULL||zero[24]!=0xeaf1ff7b5ceca249ULL)std::abort();
#else
    FourStates zero{};permutation(zero);
    if(zero[0][0]!=0xf1258f7940e1dde7ULL||zero[24][3]!=0xeaf1ff7b5ceca249ULL)std::abort();
#endif
}
void leaf(Index start,Bank &truth,Bank &selected,const Layout &layout) {
    evaluate(start,truth);
    const unsigned size=truth.size();
    // Apply coordinate differences in descending order, independently of stream.cpp.
    for(unsigned b=size/2;b;b/=2)
        for(unsigned i=b;i<size;i+=2*b)
            for(unsigned j=0;j<b;++j)
                for(int l=0;l<25;++l)truth[i+j][l]^=truth[i+j-b][l];
    selected.resize(layout.omissions.size());
    for(unsigned i=0;i<selected.size();++i)selected[i]=truth[(size-1)^layout.omissions[i]];
}
void merge(Bank &left,const Bank &right,const Layout &old) {
    const auto count=old.omissions.size();
    left.resize(count+old.at_most_two.size());
    for(unsigned j=0;j<old.at_most_two.size();++j)left[count+j]=left[old.at_most_two[j]];
    for(unsigned j=0;j<count;++j)for(int l=0;l<25;++l)left[j][l]^=right[j][l];
}
void save(const std::string &prefix,int dimension,const Bank &values,const Layout &layout) {
    std::string filename=prefix+std::to_string(dimension)+".bin";
    std::ofstream out(filename,std::ios::binary);
    if(values.size()!=layout.omissions.size())std::abort();
    for(std::size_t i=values.size();i-->0;) {
        Index mask=((Index(1)<<dimension)-1)^layout.omissions[i];
        out.write(reinterpret_cast<const char*>(&mask), dimension>32 ? 8:4);
        out.write(reinterpret_cast<const char*>(values[i].data()),sizeof(State));
    }
    out.close();if(!out)std::abort();
}
int main(int argc,char **argv) {
    if(argc!=4)return 2;
    int axes=std::stoi(argv[1]),low=std::stoi(argv[2]);
    if(axes<16||axes>36||low<8||low>16||axes<low+2)return 2;
    static_assert(std::endian::native==std::endian::little);
    check_reference();
    auto table=layouts(axes);auto prefix=std::string(argv[3]);
    constexpr int pieces=4;
    const int block_dim=axes-2;
    const Index count=Index(1)<<(block_dim-low);
    std::array<Bank,pieces> part;
    auto start=omp_get_wtime();
    #pragma omp parallel for schedule(static)
    for(int piece=0;piece<pieces;++piece) {
        Bank truth(1u<<low),current;
        std::vector<Bank> stack(block_dim-low+1);
        for(Index i=0;i<count;++i) {
            Index first=(Index(piece)*count+i)<<low;
            leaf(first,truth,current,table[low]);
            int level=0;
            for(;((i>>level)&1)!=0;++level) {
                merge(stack[level],current,table[low+level]);
                stack[level].swap(current);
            }
            if(piece==0 && i+1==(Index(1)<<level) && low+level>=axes-4)
                save(prefix,low+level,current,table[low+level]);
            stack[level].swap(current);
        }
        part[piece]=std::move(stack.back());
    }
    merge(part[0],part[1],table[block_dim]);merge(part[2],part[3],table[block_dim]);
    save(prefix,axes-1,part[0],table[axes-1]);
    merge(part[0],part[2],table[axes-1]);
    save(prefix,axes,part[0],table[axes]);
    std::cout<<axes<<" axes, "<<part[0].size()<<" retained coefficients, "<<omp_get_wtime()-start<<" s\n";
}
