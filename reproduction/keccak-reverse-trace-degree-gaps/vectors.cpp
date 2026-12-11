// SPDX-License-Identifier: Apache-2.0
#include "reverse.hpp"
int main() {
  State s{};
  for (int example=0;example<2;++example) {
    for(int r=0;r<24;++r) {
      State last=s;
      round(s,RC[r]);
      assert(step(s,r)==last);
      for (Word w:s) std::printf("%016llx ",static_cast<unsigned long long>(w));
      std::puts("");
    }
  }
}
