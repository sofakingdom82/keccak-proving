// SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
#pragma once
#include <array>
#include <cstdint>

using Word = std::uint64_t;
using Four = Word __attribute__((vector_size(32)));
using State = std::array<Word, 25>;
using FourStates = std::array<Four, 25>;
constexpr int rho[25] = {0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
constexpr Word rc[24] = {1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,
    0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,
    0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,
    0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,
    0x80000001,0x8000000080008008};

template<int R> inline Four rot(Four x) {
    if constexpr (R == 0) return x;
    else return (x << R) | (x >> (64-R));
}
template<int I> inline void permute_lane(FourStates &b, const FourStates &a, const Four *mix) {
    constexpr int x=I%5, y=I/5;
    b[y+5*((2*x+3*y)%5)]=rot<rho[I]>(a[I]^mix[x]);
    if constexpr (I<24) permute_lane<I+1>(b,a,mix);
}
template<int I> inline void nonlinear(FourStates &a, const FourStates &b) {
    constexpr int x=I%5, row=I-x;
    a[I]=b[I]^(~b[row+(x+1)%5]&b[row+(x+2)%5]);
    if constexpr (I<24) nonlinear<I+1>(a,b);
}
void permutation(FourStates &a) {
    for (auto c:rc) {
        Four parity[5], mix[5];
        for(int x=0;x<5;++x) parity[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for(int x=0;x<5;++x) mix[x]=parity[(x+4)%5]^rot<1>(parity[(x+1)%5]);
        FourStates b;
        permute_lane<0>(b,a,mix);
        nonlinear<0>(a,b);
        a[0]^=c;
    }
}
