import Profile60Boxes21
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows14
import Profile60Rows15
import Profile60Rows16
import Profile60Rows17
import Profile60Rows18
import Profile60Rows19
import Profile60Rows2
import Profile60Rows20
import Profile60Rows21
import Profile60Rows3
import Profile60Rows4
import Profile60Rows5
import Profile60Rows6
import Profile60Rows7
import Profile60Rows8
import Profile60Rows9
import Profile60Tree

namespace Profile60
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1980 : Tree := .branch 4 5 node1978 node1979
theorem valid1980 : node1980.valid ![1,5,4,0,0,0,0] ![5,10,4,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1978,valid1979⟩
def node1981 : Tree := .branch 0 1 node1959 node1980
theorem valid1981 : node1981.valid ![0,5,4,0,0,0,0] ![5,10,4,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1959,valid1980⟩
def node1982 : Tree := (.bad r856)
theorem valid1982 : node1982.valid ![0,5,4,0,0,4,0] ![5,10,4,0,5,4,3]=true := by decide +kernel
def node1983 : Tree := .branch 5 4 node1981 node1982
theorem valid1983 : node1983.valid ![0,5,4,0,0,0,0] ![5,10,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1981,valid1982⟩
def node1984 : Tree := .branch 1 5 node1950 node1983
theorem valid1984 : node1984.valid ![0,4,4,0,0,0,0] ![5,10,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1950,valid1983⟩
def node1985 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r207))) (.bad r510)))) (.branch 6 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r511))) (.bad r631))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r512))) (.bad r749))) (.bad r632)) (.bad r748))) (.bad r208)))
theorem valid1985 : node1985.valid ![0,4,4,1,0,0,0] ![0,4,4,1,4,3,3]=true := by decide +kernel
def node1986 : Tree := (.branch 6 3 (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r510)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r512))) (.bad r749))) (.bad r632)) (.bad r748))) (.bad r1571))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r207)) (.bad r3267))) (.bad r510)))) (.branch 5 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r389))) (.branch 6 1 (.branch 4 4 .skip (.bad r512)) (.bad r1572))) (.bad r632)) (.bad r748))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 4 .skip (.bad r3270))) (.bad r749))) (.branch 4 3 (.branch 6 1 .skip (.bad r1572)) (.bad r2683))) (.bad r632)) (.bad r748)))) (.bad r1571)))) (.bad r1622))
theorem valid1986 : node1986.valid ![1,4,4,1,0,0,0] ![5,4,4,1,4,3,3]=true := by decide +kernel
def node1987 : Tree := .branch 0 1 node1985 node1986
theorem valid1987 : node1987.valid ![0,4,4,1,0,0,0] ![5,4,4,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1985,valid1986⟩
def node1988 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r145))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r751))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r391))) (.branch 5 1 (.branch 6 1 .skip (.bad r515)) (.bad r741))) (.bad r214)) (.bad r514)))) (.branch 6 2 (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r392))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r743))) (.branch 4 2 (.branch 6 1 .skip (.bad r517)) (.bad r635))) (.bad r742))) (.branch 5 2 (.branch 4 3 (.branch 3 5 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r224))) (.branch 6 1 (.branch 4 2 .skip (.bad r395)) (.bad r744))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r626))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r520))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.bad r397)) (.bad r625)) (.bad r753))) (.bad r519))) (.bad r624)) (.bad r636))) (.bad r752)))
theorem valid1988 : node1988.valid ![0,4,4,2,0,0,0] ![0,4,4,7,3,2,2]=true := by decide +kernel
def node1989 : Tree := (.branch 3 3 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r633))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r514)) (.bad r741)))) (.branch 5 1 (.branch 4 3 .skip (.bad r515)) (.bad r751))) (.bad r1574))) (.branch 6 2 (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r392))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r743))) (.branch 4 2 (.branch 6 1 .skip (.bad r517)) (.bad r635))) (.bad r742))) (.branch 5 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r519)) (.bad r753)))) (.branch 4 1 (.branch 3 6 .skip (.bad r626)) (.bad r637))) (.branch 6 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r395)) (.bad r625))) (.bad r520)) (.bad r744))) (.bad r624)) (.bad r636))) (.bad r752)))
theorem valid1989 : node1989.valid ![1,4,4,2,0,0,0] ![1,4,4,6,3,2,2]=true := by decide +kernel
def node1990 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r1573)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r514)) (.bad r741)))) (.branch 5 1 (.branch 4 3 .skip (.bad r515)) (.bad r751))) (.bad r1574))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r1573)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r2685))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r741)) (.bad r3271))) (.bad r751))) (.bad r1574)) (.bad r2684))))
theorem valid1990 : node1990.valid ![2,4,4,2,0,0,0] ![5,4,4,2,3,2,2]=true := by decide +kernel
def node1991 : Tree := (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r742)) (.bad r635)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r392)) (.bad r517))) (.bad r743))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r2245))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r2246))) (.branch 5 1 (.branch 6 1 (.branch 3 6 .skip (.bad r753)) (.bad r637)) (.bad r2243))) (.bad r636)) (.bad r2244))) (.branch 3 4 (.branch 6 1 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.branch 0 4 (.branch 4 1 .skip (.bad r742)) (.bad r3273))) (.bad r635))) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r743)) (.bad r3274))) (.bad r2686))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 3 5 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 3 6 .skip (.bad r3960))) (.bad r2245))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r2246))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r753)) (.bad r3150))) (.bad r637)) (.bad r2243))) (.bad r636)) (.bad r2244)))) (.bad r2242)) (.bad r752))
theorem valid1991 : node1991.valid ![2,4,4,3,0,0,0] ![5,4,4,6,3,2,2]=true := by decide +kernel
def node1992 : Tree := .branch 3 3 node1990 node1991
theorem valid1992 : node1992.valid ![2,4,4,2,0,0,0] ![5,4,4,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1990,valid1991⟩
def node1993 : Tree := .branch 0 2 node1989 node1992
theorem valid1993 : node1993.valid ![1,4,4,2,0,0,0] ![5,4,4,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1989,valid1992⟩
def node1994 : Tree := (.bad r1623)
theorem valid1994 : node1994.valid ![1,4,4,7,0,0,0] ![5,4,4,7,3,2,2]=true := by decide +kernel
def node1995 : Tree := .branch 3 7 node1993 node1994
theorem valid1995 : node1995.valid ![1,4,4,2,0,0,0] ![5,4,4,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1993,valid1994⟩
def node1996 : Tree := .branch 0 1 node1988 node1995
theorem valid1996 : node1996.valid ![0,4,4,2,0,0,0] ![5,4,4,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1988,valid1995⟩
def node1997 : Tree := (.bad r634)
theorem valid1997 : node1997.valid ![0,4,4,2,4,0,0] ![5,4,4,7,4,2,2]=true := by decide +kernel
def node1998 : Tree := .branch 4 4 node1996 node1997
theorem valid1998 : node1998.valid ![0,4,4,2,0,0,0] ![5,4,4,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1996,valid1997⟩
def node1999 : Tree := (.bad r513)
theorem valid1999 : node1999.valid ![0,4,4,2,0,0,3] ![5,4,4,7,4,2,3]=true := by decide +kernel
def node2000 : Tree := .branch 6 3 node1998 node1999
theorem valid2000 : node2000.valid ![0,4,4,2,0,0,0] ![5,4,4,7,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1998,valid1999⟩
def node2001 : Tree := (.bad r750)
theorem valid2001 : node2001.valid ![0,4,4,2,0,3,0] ![5,4,4,7,4,3,3]=true := by decide +kernel
def node2002 : Tree := .branch 5 3 node2000 node2001
theorem valid2002 : node2002.valid ![0,4,4,2,0,0,0] ![5,4,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2000,valid2001⟩
def node2003 : Tree := .branch 3 2 node1987 node2002
theorem valid2003 : node2003.valid ![0,4,4,1,0,0,0] ![5,4,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1987,valid2002⟩
def node2004 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r510))) (.bad r859))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r389))) (.branch 6 1 (.branch 4 4 .skip (.bad r512)) (.bad r851))) (.bad r632)) (.bad r748))) (.bad r208)) (.bad r850)))
theorem valid2004 : node2004.valid ![0,5,4,1,0,0,0] ![0,5,4,1,4,3,3]=true := by decide +kernel
def node2005 : Tree := (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r852)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r514)) (.bad r741)))) (.branch 5 1 (.branch 4 3 .skip (.bad r515)) (.bad r751))) (.bad r853))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r742)) (.bad r635)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r392)) (.bad r517))) (.bad r743))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r519)) (.bad r753)))) (.branch 3 5 (.branch 4 1 .skip (.bad r637)) (.bad r862))) (.branch 4 1 (.branch 6 1 (.branch 3 6 .skip (.bad r520)) (.bad r744)) (.bad r861))) (.bad r636))) (.bad r860)) (.bad r752))) (.bad r634)) (.bad r513)) (.bad r750))
theorem valid2005 : node2005.valid ![0,5,4,2,0,0,0] ![0,5,4,6,4,3,3]=true := by decide +kernel
def node2006 : Tree := .branch 3 2 node2004 node2005
theorem valid2006 : node2006.valid ![0,5,4,1,0,0,0] ![0,5,4,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2004,valid2005⟩
def node2007 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r510)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r851))) (.branch 5 1 (.branch 6 1 .skip (.bad r749)) (.bad r969))) (.bad r632)) (.bad r748))) (.bad r850))) (.branch 5 3 (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r1095)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r748)) (.bad r969)))) (.branch 5 1 (.branch 4 3 .skip (.bad r749)) (.bad r1098))) (.bad r1097))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r1341))) (.branch 6 2 (.branch 1 10 .skip (.bad r1436)) (.bad r859))) (.bad r1095))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 1 9 .skip (.bad r1342))) (.bad r1215))) (.branch 4 2 (.branch 6 1 .skip (.bad r1098)) (.bad r1216))) (.bad r1097)) (.bad r1214)))) (.bad r1096)))
theorem valid2007 : node2007.valid ![0,6,4,1,0,0,0] ![0,10,4,1,3,3,2]=true := by decide +kernel
def node2008 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r972))) (.branch 4 2 (.branch 6 1 .skip (.bad r751)) (.bad r973))) (.bad r853)) (.bad r971))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 .skip (.bad r743))) (.branch 6 1 (.branch 4 2 .skip (.bad r635)) (.bad r974))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r862))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r978))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r637)) (.bad r861)) (.bad r979))) (.bad r977))) (.bad r860)) (.bad r752)) (.bad r975)))
theorem valid2008 : node2008.valid ![0,6,4,2,0,0,0] ![0,6,4,6,3,2,2]=true := by decide +kernel
def node2009 : Tree := (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 1 8 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r971)) (.bad r973)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r852)) (.bad r751))) (.bad r972))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r977)) (.bad r979)))) (.branch 3 4 (.branch 4 1 .skip (.bad r976)) (.bad r1102))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.bad r978)) (.bad r974)) (.bad r1101))) (.bad r975))) (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 4 (.branch 3 3 (.branch 1 10 .skip (.branch 4 2 .skip (.bad r1344))) (.branch 4 2 (.branch 1 10 .skip (.bad r1439)) (.bad r1220))) (.bad r1222))) (.branch 4 1 (.branch 3 3 .skip (.branch 1 9 (.branch 3 4 .skip (.bad r1102)) (.bad r1345))) (.bad r1219))) (.branch 6 1 (.branch 3 4 (.branch 4 2 (.branch 3 3 (.branch 4 1 .skip (.branch 1 9 .skip (.bad r1343))) (.branch 1 9 (.branch 4 1 .skip (.bad r1101)) (.bad r1346))) (.bad r973)) (.bad r1221)) (.bad r1217))) (.bad r1223)) (.bad r1218))) (.bad r1103)) (.bad r1100)) (.bad r1099))
theorem valid2009 : node2009.valid ![0,7,4,2,0,0,0] ![0,10,4,6,3,2,2]=true := by decide +kernel
def node2010 : Tree := .branch 1 7 node2008 node2009
theorem valid2010 : node2010.valid ![0,6,4,2,0,0,0] ![0,10,4,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2008,valid2009⟩
def node2011 : Tree := (.bad r750)
theorem valid2011 : node2011.valid ![0,6,4,2,0,3,0] ![0,10,4,6,3,3,2]=true := by decide +kernel
def node2012 : Tree := .branch 5 3 node2010 node2011
theorem valid2012 : node2012.valid ![0,6,4,2,0,0,0] ![0,10,4,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2010,valid2011⟩
def node2013 : Tree := .branch 3 2 node2007 node2012
theorem valid2013 : node2013.valid ![0,6,4,1,0,0,0] ![0,10,4,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2007,valid2012⟩
def node2014 : Tree := (.bad r970)
theorem valid2014 : node2014.valid ![0,6,4,1,4,0,0] ![0,10,4,6,4,3,2]=true := by decide +kernel
def node2015 : Tree := .branch 4 4 node2013 node2014
theorem valid2015 : node2015.valid ![0,6,4,1,0,0,0] ![0,10,4,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2013,valid2014⟩
def node2016 : Tree := (.bad r958)
theorem valid2016 : node2016.valid ![0,6,4,1,0,0,3] ![0,10,4,6,4,3,3]=true := by decide +kernel
def node2017 : Tree := .branch 6 3 node2015 node2016
theorem valid2017 : node2017.valid ![0,6,4,1,0,0,0] ![0,10,4,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2015,valid2016⟩
def node2018 : Tree := .branch 1 6 node2006 node2017
theorem valid2018 : node2018.valid ![0,5,4,1,0,0,0] ![0,10,4,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2006,valid2017⟩
def node2019 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r510)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r749))) (.branch 4 3 (.branch 6 1 .skip (.bad r851)) (.bad r1678))) (.bad r632)) (.bad r748))) (.bad r850)))
theorem valid2019 : node2019.valid ![1,5,4,1,0,0,0] ![1,5,4,1,4,3,2]=true := by decide +kernel
def node2020 : Tree := (.branch 4 4 (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r207)) (.bad r510)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r851))) (.branch 5 1 (.branch 6 1 .skip (.bad r749)) (.bad r1678))) (.bad r632)) (.bad r748))) (.bad r850))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3389))) (.bad r2728))) (.bad r859))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r748)) (.bad r1678)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r631)) (.bad r851)) (.bad r3390))) (.bad r749))) (.bad r850)) (.bad r2729)))) (.bad r2302))
theorem valid2020 : node2020.valid ![2,5,4,1,0,0,0] ![5,5,4,1,4,3,2]=true := by decide +kernel
def node2021 : Tree := .branch 0 2 node2019 node2020
theorem valid2021 : node2021.valid ![1,5,4,1,0,0,0] ![5,5,4,1,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2019,valid2020⟩
def node2022 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r515))) (.branch 6 1 (.branch 4 3 .skip (.bad r741)) (.bad r751))) (.bad r853)) (.bad r1679))) (.branch 6 2 (.branch 4 3 (.branch 3 4 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r742)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r743)) (.bad r1681))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 5 .skip (.bad r862))) (.branch 3 5 (.branch 6 1 .skip (.bad r744)) (.bad r1683))) (.branch 3 5 (.branch 5 1 (.branch 6 1 .skip (.bad r637)) (.bad r861)) (.bad r1684))) (.bad r636)) (.bad r1682))) (.bad r860)) (.bad r752)))
theorem valid2022 : node2022.valid ![1,5,4,2,0,0,0] ![1,5,4,6,3,2,2]=true := by decide +kernel
def node2023 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1680))) (.branch 4 2 (.branch 6 1 .skip (.bad r751)) (.bad r2303))) (.bad r853)) (.bad r1679))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r1682)) (.bad r1684)))) (.branch 4 1 (.branch 3 5 .skip (.bad r862)) (.bad r2305))) (.branch 6 1 (.branch 3 5 (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r635)) (.bad r861))) (.bad r1683)) (.bad r1681))) (.bad r860)) (.bad r752)) (.bad r2304)))
theorem valid2023 : node2023.valid ![2,5,4,2,0,0,0] ![2,5,4,5,3,2,2]=true := by decide +kernel
def node2024 : Tree := (.branch 4 3 (.branch 3 3 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r751))) (.branch 5 1 (.branch 6 1 .skip (.bad r1680)) (.bad r2303))) (.bad r853)) (.bad r1679))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1679)) (.bad r2303)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1680)) (.bad r3394))) (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1679)) (.bad r2303)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1680)) (.bad r3394)))) (.bad r3393))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.branch 0 4 (.branch 3 4 .skip (.bad r1682)) (.bad r3395))) (.bad r1684))) (.branch 3 4 (.branch 4 1 .skip (.bad r2305)) (.bad r2732))) (.branch 4 1 (.branch 6 1 (.branch 3 4 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r1683)) (.bad r3396))) (.bad r1681)) (.bad r2731))) (.bad r752)) (.bad r2304))) (.bad r2730))
theorem valid2024 : node2024.valid ![3,5,4,2,0,0,0] ![5,5,4,5,3,2,2]=true := by decide +kernel
def node2025 : Tree := .branch 0 3 node2023 node2024
theorem valid2025 : node2025.valid ![2,5,4,2,0,0,0] ![5,5,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2023,valid2024⟩
def node2026 : Tree := (.bad r2306)
theorem valid2026 : node2026.valid ![2,5,4,6,0,0,0] ![5,5,4,6,3,2,2]=true := by decide +kernel
def node2027 : Tree := .branch 3 6 node2025 node2026
theorem valid2027 : node2027.valid ![2,5,4,2,0,0,0] ![5,5,4,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2025,valid2026⟩
def node2028 : Tree := .branch 0 2 node2022 node2027
theorem valid2028 : node2028.valid ![1,5,4,2,0,0,0] ![5,5,4,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2022,valid2027⟩
def node2029 : Tree := (.bad r634)
theorem valid2029 : node2029.valid ![1,5,4,2,4,0,0] ![5,5,4,6,4,2,2]=true := by decide +kernel
def node2030 : Tree := .branch 4 4 node2028 node2029
theorem valid2030 : node2030.valid ![1,5,4,2,0,0,0] ![5,5,4,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2028,valid2029⟩
def node2031 : Tree := (.bad r750)
theorem valid2031 : node2031.valid ![1,5,4,2,0,3,0] ![5,5,4,6,4,3,2]=true := by decide +kernel
def node2032 : Tree := .branch 5 3 node2030 node2031
theorem valid2032 : node2032.valid ![1,5,4,2,0,0,0] ![5,5,4,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2030,valid2031⟩
def node2033 : Tree := .branch 3 2 node2021 node2032
theorem valid2033 : node2033.valid ![1,5,4,1,0,0,0] ![5,5,4,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2021,valid2032⟩
def node2034 : Tree := (.branch 3 2 (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r859))) (.bad r1763))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r748)) (.bad r969)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r631)) (.bad r851))) (.bad r749))) (.bad r850)) (.bad r1764))) (.branch 4 3 (.branch 5 3 (.branch 3 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r633)) (.bad r852)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r751))) (.branch 5 1 (.branch 6 1 .skip (.bad r972)) (.bad r973))) (.bad r853)) (.bad r971))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r977)) (.bad r979)))) (.branch 3 4 (.branch 4 1 .skip (.bad r976)) (.bad r1767))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.bad r978)) (.bad r974)) (.bad r1766))) (.bad r752)) (.bad r975))) (.bad r750)) (.bad r1765)))
theorem valid2034 : node2034.valid ![1,6,4,1,0,0,0] ![1,6,4,5,3,3,2]=true := by decide +kernel
def node2035 : Tree := (.branch 1 8 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r1095)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r749))) (.branch 6 1 (.branch 4 3 .skip (.bad r969)) (.bad r1098))) (.bad r1097)) (.bad r1838))) (.branch 4 3 (.branch 1 9 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r1095)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1098))) (.branch 5 1 (.branch 6 1 .skip (.bad r1215)) (.bad r1216))) (.bad r1097)) (.bad r1214))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1214)) (.bad r1216)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1215)) (.bad r1956))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r1438))) (.branch 4 1 (.branch 6 1 .skip (.bad r1436)) (.bad r1996))) (.bad r1437))) (.bad r1341))) (.bad r1906)))
theorem valid2035 : node2035.valid ![1,7,4,1,0,0,0] ![1,10,4,1,3,2,2]=true := by decide +kernel
def node2036 : Tree := (.branch 6 2 (.branch 4 3 (.branch 1 8 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r971)) (.bad r973)))) (.branch 5 1 (.branch 4 2 .skip (.bad r972)) (.bad r1840))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r1102))) (.branch 3 4 (.branch 6 1 .skip (.bad r974)) (.bad r1842))) (.branch 3 4 (.branch 5 1 (.branch 6 1 .skip (.bad r976)) (.bad r1101)) (.bad r1843))) (.bad r975)) (.bad r1841))) (.branch 5 2 (.branch 3 5 (.branch 5 1 (.branch 6 1 (.branch 1 9 (.branch 3 3 .skip (.branch 4 1 .skip (.branch 3 4 (.branch 4 2 .skip (.bad r1220)) (.bad r1222)))) (.branch 4 2 (.branch 3 3 .skip (.branch 4 1 (.branch 1 10 .skip (.branch 3 4 .skip (.bad r1440))) (.bad r1957))) (.bad r1344))) (.branch 3 3 (.branch 4 1 .skip (.bad r1219)) (.bad r1908))) (.branch 4 1 (.branch 6 1 (.branch 3 3 .skip (.branch 1 9 (.branch 3 4 .skip (.bad r1221)) (.bad r1346))) (.bad r1217)) (.bad r1907))) (.bad r1223)) (.bad r1218))) (.bad r1100)) (.bad r1099))
theorem valid2036 : node2036.valid ![1,7,4,2,0,0,0] ![1,10,4,5,3,2,2]=true := by decide +kernel
def node2037 : Tree := .branch 3 2 node2035 node2036
theorem valid2037 : node2037.valid ![1,7,4,1,0,0,0] ![1,10,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2035,valid2036⟩
def node2038 : Tree := (.bad r1096)
theorem valid2038 : node2038.valid ![1,7,4,1,0,3,0] ![1,10,4,5,3,3,2]=true := by decide +kernel
def node2039 : Tree := .branch 5 3 node2037 node2038
theorem valid2039 : node2039.valid ![1,7,4,1,0,0,0] ![1,10,4,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2037,valid2038⟩
def node2040 : Tree := .branch 1 7 node2034 node2039
theorem valid2040 : node2040.valid ![1,6,4,1,0,0,0] ![1,10,4,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2034,valid2039⟩
def node2041 : Tree := (.branch 1 7 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r859)) (.bad r1763)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r748)) (.bad r969)))) (.branch 5 1 (.branch 4 3 .skip (.bad r749)) (.bad r2345))) (.bad r1764))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 9 .skip (.branch 6 2 .skip (.bad r1341))) (.branch 6 2 (.branch 1 9 .skip (.bad r1956)) (.bad r859))) (.bad r1095))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 1 8 .skip (.bad r1906))) (.bad r1839))) (.branch 4 2 (.branch 6 1 .skip (.bad r1098)) (.bad r2388))) (.bad r1097)) (.bad r1838))))
theorem valid2041 : node2041.valid ![2,6,4,1,0,0,0] ![2,9,4,1,3,2,2]=true := by decide +kernel
def node2042 : Tree := (.branch 1 9 (.branch 4 1 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 8 .skip (.bad r2434)) (.bad r859))) (.bad r1763))) (.branch 1 8 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 1 7 (.branch 5 1 .skip (.bad r859)) (.bad r3583))) (.bad r1763))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 1 7 .skip (.bad r2840))) (.branch 4 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r2782))) (.branch 6 1 (.branch 4 2 .skip (.branch 0 4 (.branch 1 7 (.branch 4 3 .skip (.bad r969)) (.bad r2388)) (.bad r3501))) (.bad r2345))) (.bad r1764)) (.bad r2781))) .skip)
theorem valid2042 : node2042.valid ![3,6,4,1,0,0,0] ![5,9,4,1,3,2,2]=true := by decide +kernel
def node2043 : Tree := .branch 0 3 node2041 node2042
theorem valid2043 : node2043.valid ![2,6,4,1,0,0,0] ![5,9,4,1,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2041,valid2042⟩
def node2044 : Tree := (.branch 1 7 (.branch 3 3 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r971)) (.bad r973)))) (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r852)) (.bad r751))) (.bad r972))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 4 .skip (.bad r1767))) (.branch 3 4 (.branch 6 1 .skip (.bad r974)) (.bad r2348))) (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.bad r979)) (.bad r976)) (.bad r1766))) (.bad r975)) (.bad r2347))) (.branch 5 2 (.branch 3 3 (.branch 5 1 (.branch 4 1 .skip (.branch 6 1 (.branch 1 9 .skip (.branch 4 2 .skip (.bad r1344))) (.bad r2390))) (.branch 6 1 (.branch 4 1 .skip (.branch 1 8 (.branch 4 2 .skip (.bad r973)) (.bad r1907))) (.bad r1840))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 1 8 .skip (.bad r1223))) (.branch 1 8 (.branch 3 4 .skip (.bad r1102)) (.bad r1908))) (.branch 1 8 (.branch 3 4 (.branch 6 1 .skip (.bad r974)) (.bad r1842)) (.bad r2436))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 1 9 .skip (.bad r1957)) (.bad r976)) (.bad r1101)) (.bad r1843))) (.bad r1841))) (.bad r2389)))
theorem valid2044 : node2044.valid ![2,6,4,2,0,0,0] ![2,9,4,5,2,2,1]=true := by decide +kernel
def node2045 : Tree := (.branch 1 9 (.branch 3 3 (.branch 6 1 (.branch 0 4 (.branch 1 7 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r971)) (.bad r973)))) (.branch 5 2 (.branch 4 1 .skip (.branch 5 1 (.branch 1 8 .skip (.branch 4 2 .skip (.bad r2435))) (.bad r2841))) (.bad r2389))) (.branch 1 8 (.branch 5 2 (.branch 4 1 .skip (.branch 0 5 (.branch 5 1 .skip (.branch 1 7 (.branch 4 2 .skip (.bad r973)) (.bad r2841))) (.branch 1 7 (.branch 5 1 .skip (.bad r4064)) .skip))) (.bad r3502)) .skip)) (.branch 5 1 (.branch 4 1 .skip (.branch 0 4 (.branch 1 7 (.branch 4 2 .skip (.bad r972)) (.bad r2390)) (.bad r3503))) (.bad r2783))) (.branch 4 2 (.branch 5 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 4 .skip (.branch 3 5 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 4 (.branch 1 7 .skip (.bad r2843)) (.bad r3504)))) (.branch 1 7 (.branch 3 4 .skip (.bad r1767)) (.bad r2842))) (.branch 3 4 (.branch 6 1 (.branch 1 7 .skip (.branch 0 4 (.branch 1 8 .skip (.bad r2436)) (.bad r3585))) (.bad r974)) (.bad r2348))) (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 1 8 .skip (.bad r2893)) (.bad r976)) (.bad r1766)) (.bad r2784))) (.bad r975)) (.bad r2347))) .skip)
theorem valid2045 : node2045.valid ![3,6,4,2,0,0,0] ![5,9,4,5,2,2,1]=true := by decide +kernel
def node2046 : Tree := .branch 0 3 node2044 node2045
theorem valid2046 : node2046.valid ![2,6,4,2,0,0,0] ![5,9,4,5,2,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2044,valid2045⟩
def node2047 : Tree := (.bad r1765)
theorem valid2047 : node2047.valid ![2,6,4,2,3,0,0] ![5,9,4,5,3,2,1]=true := by decide +kernel
def node2048 : Tree := .branch 4 3 node2046 node2047
theorem valid2048 : node2048.valid ![2,6,4,2,0,0,0] ![5,9,4,5,3,2,1]=true := Bool.and_eq_true_iff.mpr ⟨valid2046,valid2047⟩
def node2049 : Tree := (.bad r2346)
theorem valid2049 : node2049.valid ![2,6,4,2,0,0,2] ![5,9,4,5,3,2,2]=true := by decide +kernel
def node2050 : Tree := .branch 6 2 node2048 node2049
theorem valid2050 : node2050.valid ![2,6,4,2,0,0,0] ![5,9,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2048,valid2049⟩
def node2051 : Tree := .branch 3 2 node2043 node2050
theorem valid2051 : node2051.valid ![2,6,4,1,0,0,0] ![5,9,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2043,valid2050⟩
def node2052 : Tree := .skip
theorem valid2052 : node2052.valid ![2,10,4,1,0,0,0] ![5,10,4,5,3,2,2]=true := by decide +kernel
def node2053 : Tree := .branch 1 10 node2051 node2052
theorem valid2053 : node2053.valid ![2,6,4,1,0,0,0] ![5,10,4,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2051,valid2052⟩
def node2054 : Tree := (.bad r2344)
theorem valid2054 : node2054.valid ![2,6,4,1,0,3,0] ![5,10,4,5,3,3,2]=true := by decide +kernel
def node2055 : Tree := .branch 5 3 node2053 node2054
theorem valid2055 : node2055.valid ![2,6,4,1,0,0,0] ![5,10,4,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2053,valid2054⟩
def node2056 : Tree := .branch 0 2 node2040 node2055
theorem valid2056 : node2056.valid ![1,6,4,1,0,0,0] ![5,10,4,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2040,valid2055⟩
def node2057 : Tree := (.bad r1768)
theorem valid2057 : node2057.valid ![1,6,4,6,0,0,0] ![5,10,4,6,3,3,2]=true := by decide +kernel
def node2058 : Tree := .branch 3 6 node2056 node2057
theorem valid2058 : node2058.valid ![1,6,4,1,0,0,0] ![5,10,4,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2056,valid2057⟩
def node2059 : Tree := (.bad r970)
theorem valid2059 : node2059.valid ![1,6,4,1,4,0,0] ![5,10,4,6,4,3,2]=true := by decide +kernel
def node2060 : Tree := .branch 4 4 node2058 node2059
theorem valid2060 : node2060.valid ![1,6,4,1,0,0,0] ![5,10,4,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2058,valid2059⟩
def node2061 : Tree := .branch 1 6 node2033 node2060
theorem valid2061 : node2061.valid ![1,5,4,1,0,0,0] ![5,10,4,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2033,valid2060⟩
def node2062 : Tree := (.bad r1622)
theorem valid2062 : node2062.valid ![1,5,4,1,0,0,3] ![5,10,4,6,4,3,3]=true := by decide +kernel
def node2063 : Tree := .branch 6 3 node2061 node2062
theorem valid2063 : node2063.valid ![1,5,4,1,0,0,0] ![5,10,4,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2061,valid2062⟩
def node2064 : Tree := .branch 0 1 node2018 node2063
theorem valid2064 : node2064.valid ![0,5,4,1,0,0,0] ![5,10,4,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2018,valid2063⟩
def node2065 : Tree := (.bad r863)
theorem valid2065 : node2065.valid ![0,5,4,7,0,0,0] ![5,10,4,7,4,3,3]=true := by decide +kernel
def node2066 : Tree := .branch 3 7 node2064 node2065
theorem valid2066 : node2066.valid ![0,5,4,1,0,0,0] ![5,10,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2064,valid2065⟩
def node2067 : Tree := .branch 1 5 node2003 node2066
theorem valid2067 : node2067.valid ![0,4,4,1,0,0,0] ![5,10,4,7,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2003,valid2066⟩
def node2068 : Tree := (.bad r739)
theorem valid2068 : node2068.valid ![0,4,4,1,5,0,0] ![5,10,4,7,5,3,3]=true := by decide +kernel
def node2069 : Tree := .branch 4 5 node2067 node2068
theorem valid2069 : node2069.valid ![0,4,4,1,0,0,0] ![5,10,4,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2067,valid2068⟩

end
end Profile60
