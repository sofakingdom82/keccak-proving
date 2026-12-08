import Bounds50
import Boxes50Part23
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node989 : Tree 2205 125 := .branch 9 1 node990 node993
theorem node989_ok : node989.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7) 2 5) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node990_ok,node993_ok⟩

def node994 : Tree 2205 125 := (.branch 1 4 (.branch 3 1 (.branch 4 1 (.branch 9 1 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 1752))) (.bad 88)) (.bad 1725)) (.bad 1723)) (.bad 1728))
theorem node994_ok : node994.valid bad endpoint (put (put (put lower 2 1) 6 2) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7) 2 5)=true := by decide +kernel

def node988 : Tree 2205 125 := .branch 2 5 node989 node994
theorem node988_ok : node988.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node989_ok,node994_ok⟩

def node995 : Tree 2205 125 := (.branch 1 4 (.branch 3 1 (.branch 4 1 (.branch 1 3 (.branch 0 3 (.branch 9 1 .skip (.bad 88)) (.branch 1 1 (.branch 9 1 .skip (.bad 88)) (.bad 1753))) (.bad 1719)) (.bad 1725)) (.bad 1723)) (.bad 1719))
theorem node995_ok : node995.valid bad endpoint (put (put (put lower 2 1) 6 2) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7)=true := by decide +kernel

def node987 : Tree 2205 125 := .branch 2 6 node988 node995
theorem node987_ok : node987.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node988_ok,node995_ok⟩

def node996 : Tree 2205 125 := (.branch 2 4 (.branch 3 1 (.branch 2 3 (.branch 0 5 (.branch 0 4 (.branch 4 1 (.branch 9 1 (.branch 0 3 .skip (.branch 2 2 .skip (.bad 1754))) (.bad 88)) (.branch 0 1 (.branch 2 2 (.branch 9 1 .skip (.bad 88)) (.bad 1732)) (.bad 1730))) .skip) .skip) (.bad 1729)) (.bad 1720)) (.bad 1729))
theorem node996_ok : node996.valid bad endpoint (put (put (put lower 2 1) 6 2) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8)=true := by decide +kernel

def node986 : Tree 2205 125 := .branch 1 8 node987 node996
theorem node986_ok : node986.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node987_ok,node996_ok⟩

def node997 : Tree 2205 125 := (.branch 0 3 (.branch 2 4 (.branch 3 1 (.branch 4 1 (.branch 2 3 (.branch 9 1 (.branch 0 1 .skip (.branch 2 2 .skip (.bad 1755))) (.bad 88)) (.bad 1729)) (.bad 257)) (.bad 1720)) (.bad 1729)) .skip)
theorem node997_ok : node997.valid bad endpoint (put (put (put lower 2 1) 6 2) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0)=true := by decide +kernel

def node985 : Tree 2205 125 := .branch 1 9 node986 node997
theorem node985_ok : node985.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node986_ok,node997_ok⟩

def node998 : Tree 2205 125 := (.branch 2 4 (.branch 3 1 (.branch 4 1 (.branch 2 3 (.branch 1 9 (.branch 9 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 2 .skip (.bad 1758))) (.branch 0 5 (.branch 1 7 (.branch 2 2 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 1757))) (.branch 0 1 .skip (.bad 1759))) (.bad 1722)) (.bad 1756)))) (.bad 88)) (.bad 1722)) (.bad 1726)) (.bad 261)) (.bad 1727)) (.bad 1726))
theorem node998_ok : node998.valid bad endpoint (put (put (put lower 2 1) 6 2) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9)=true := by decide +kernel

def node984 : Tree 2205 125 := .branch 5 1 node985 node998
theorem node984_ok : node984.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node985_ok,node998_ok⟩

def node999 : Tree 2205 125 := (.branch 2 2 (.branch 0 3 (.branch 3 1 (.branch 4 1 (.branch 5 1 (.branch 0 2 (.branch 9 1 .skip (.bad 88)) .skip) (.bad 1722)) (.bad 257)) (.bad 1720)) .skip) (.bad 1718))
theorem node999_ok : node999.valid bad endpoint (put (put (put lower 2 1) 6 2) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1)=true := by decide +kernel

def node983 : Tree 2205 125 := .branch 1 10 node984 node999
theorem node983_ok : node983.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node984_ok,node999_ok⟩

def node1000 : Tree 2205 125 := (.bad 84)
theorem node1000_ok : node1000.valid bad endpoint (put (put (put lower 2 1) 6 2) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6)=true := by decide +kernel

def node982 : Tree 2205 125 := .branch 9 2 node983 node1000
theorem node982_ok : node982.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node983_ok,node1000_ok⟩

def node1001 : Tree 2205 125 := (.bad 19)
theorem node1001_ok : node1001.valid bad endpoint (put (put (put lower 2 1) 6 2) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7)=true := by decide +kernel

def node981 : Tree 2205 125 := .branch 2 7 node982 node1001
theorem node981_ok : node981.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node982_ok,node1001_ok⟩

def node1002 : Tree 2205 125 := (.bad 19)
theorem node1002_ok : node1002.valid bad endpoint (put (put (put lower 2 1) 6 2) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8)=true := by decide +kernel

def node980 : Tree 2205 125 := .branch 2 8 node981 node1002
theorem node980_ok : node980.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9) 2 8)=true := Bool.and_eq_true_iff.mpr ⟨node981_ok,node1002_ok⟩

def node1003 : Tree 2205 125 := (.bad 19)
theorem node1003_ok : node1003.valid bad endpoint (put (put (put lower 2 1) 6 2) 2 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9)=true := by decide +kernel

def node979 : Tree 2205 125 := .branch 2 9 node980 node1003
theorem node979_ok : node979.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node980_ok,node1003_ok⟩

def node1004 : Tree 2205 125 := (.bad 19)
theorem node1004_ok : node1004.valid bad endpoint (put (put (put lower 2 1) 6 2) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2)=true := by decide +kernel

def node978 : Tree 2205 125 := .branch 2 10 node979 node1004
theorem node978_ok : node978.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node979_ok,node1004_ok⟩

def node1005 : Tree 2205 125 := (.bad 650)
theorem node1005_ok : node1005.valid bad endpoint (put (put (put lower 2 1) 6 2) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0)=true := by decide +kernel

def node977 : Tree 2205 125 := .branch 3 3 node978 node1005
theorem node977_ok : node977.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node978_ok,node1005_ok⟩

def node1006 : Tree 2205 125 := (.bad 87)
theorem node1006_ok : node1006.valid bad endpoint (put (put (put lower 2 1) 6 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0)=true := by decide +kernel

def node976 : Tree 2205 125 := .branch 8 1 node977 node1006
theorem node976_ok : node976.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node977_ok,node1006_ok⟩

def node1007 : Tree 2205 125 := (.bad 633)
theorem node1007_ok : node1007.valid bad endpoint (put (put (put lower 2 1) 6 2) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1)=true := by decide +kernel

def node975 : Tree 2205 125 := .branch 7 1 node976 node1007
theorem node975_ok : node975.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node976_ok,node1007_ok⟩

def node1008 : Tree 2205 125 := (.bad 642)
theorem node1008_ok : node1008.valid bad endpoint (put (put (put lower 2 1) 6 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10)=true := by decide +kernel

def node974 : Tree 2205 125 := .branch 4 2 node975 node1008
theorem node974_ok : node974.valid bad endpoint (put (put lower 2 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node975_ok,node1008_ok⟩

def node388 : Tree 2205 125 := .branch 6 2 node389 node974
theorem node388_ok : node388.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node389_ok,node974_ok⟩

def node1009 : Tree 2205 125 := (.branch 3 1 (.branch 6 1 (.branch 4 2 (.branch 1 5 (.branch 7 1 (.branch 8 1 (.branch 1 4 (.branch 0 5 (.branch 9 2 (.branch 5 1 (.branch 4 1 (.branch 9 1 (.branch 1 3 (.branch 0 2 .skip (.branch 1 2 (.branch 0 4 .skip (.branch 1 1 .skip (.row 106))) (.branch 0 3 (.row 105) (.bad 1762)))) (.branch 0 1 (.row 104) (.bad 1763))) (.bad 25)) (.branch 0 2 (.branch 1 1 (.branch 9 1 (.branch 0 1 .skip (.row 107)) (.bad 694)) (.bad 1713)) (.bad 1760))) (.branch 0 1 (.branch 1 1 (.branch 4 1 (.branch 9 1 (.row 108) (.bad 695)) (.bad 1700)) (.bad 1761)) (.bad 1709))) (.bad 10)) (.bad 652)) (.bad 653)) (.bad 23)) (.bad 21)) (.bad 653)) (.bad 14)) (.bad 18)) (.bad 11))
theorem node1009_ok : node1009.valid bad endpoint (put (put lower 2 1) 2 11) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11)=true := by decide +kernel

def node387 : Tree 2205 125 := .branch 2 11 node388 node1009
theorem node387_ok : node387.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0) 2 11)=true := Bool.and_eq_true_iff.mpr ⟨node388_ok,node1009_ok⟩

def node1010 : Tree 2205 125 := (.branch 3 1 (.branch 4 1 (.branch 6 1 (.branch 1 5 (.branch 1 2 (.branch 5 1 (.branch 7 1 (.branch 8 1 (.branch 0 5 (.branch 0 4 (.branch 9 1 (.branch 1 1 (.branch 0 3 .skip (.row 109)) (.branch 0 1 .skip (.branch 0 2 (.row 110) (.bad 1764)))) (.bad 25)) (.bad 645)) (.bad 645)) (.bad 23)) (.bad 21)) (.bad 16)) (.bad 646)) (.bad 646)) (.bad 18)) (.bad 13)) (.bad 11))
theorem node1010_ok : node1010.valid bad endpoint (put (put lower 2 1) 2 12) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0)=true := by decide +kernel

def node386 : Tree 2205 125 := .branch 2 12 node387 node1010
theorem node386_ok : node386.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node387_ok,node1010_ok⟩

def node1025 : Tree 2205 125 := (.branch 2 2 (.branch 1 8 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 1 .skip (.branch 3 1 .skip (.bad 1776)))) (.branch 2 4 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 1 .skip (.bad 1777))) (.branch 1 1 .skip (.branch 1 7 (.branch 2 3 (.branch 1 6 .skip (.branch 0 2 .skip (.branch 3 1 .skip (.bad 1780)))) (.branch 3 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 1781))) (.branch 0 3 (.branch 1 6 .skip (.bad 1778)) (.branch 1 4 .skip (.bad 1782))))) (.branch 2 3 (.branch 3 1 .skip (.bad 1777)) (.bad 1779))))) (.branch 0 5 (.branch 0 4 (.branch 2 3 (.branch 3 1 .skip (.bad 1777)) (.branch 0 1 (.branch 3 1 .skip (.bad 1778)) (.bad 1779))) .skip) .skip)) (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 3 1 (.branch 0 1 .skip (.branch 2 5 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 1783))) (.branch 0 3 (.branch 1 5 .skip (.bad 1775)) (.branch 1 3 .skip (.bad 1784))))) (.bad 1771)) (.bad 1774)) (.bad 1774)) (.bad 1774)))))
theorem node1025_ok : node1025.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1) 1 9) 1 8) 9 0) 4 0)=true := by decide +kernel

def node1026 : Tree 2205 125 := (.branch 2 3 (.branch 3 1 (.branch 1 1 .skip (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 2 .skip (.bad 1785))) (.branch 1 7 (.branch 2 2 .skip (.bad 1787)) (.bad 1786))) (.bad 1767)))) (.bad 1772)) (.bad 1773))
theorem node1026_ok : node1026.valid bad endpoint (put (put (put lower 2 1) 12 1) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1) 1 9) 1 8) 9 0)=true := by decide +kernel

def node1024 : Tree 2205 125 := .branch 4 1 node1025 node1026
theorem node1024_ok : node1024.valid bad endpoint (put (put lower 2 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1) 1 9) 1 8) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1025_ok,node1026_ok⟩

def node1027 : Tree 2205 125 := (.bad 111)
theorem node1027_ok : node1027.valid bad endpoint (put (put (put lower 2 1) 12 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 5 3) 8 1) 6 2) 3 7) 13 0) 4 4) 7 1) 2 12) 3 3) 5 1) 10 0) 11 0) 6 0) 4 1) 2 6) 7 0) 8 0) 3 2) 2 5) 9 1) 5 0) 3 1) 1 9) 1 8)=true := by decide +kernel
end Exhaustive50
