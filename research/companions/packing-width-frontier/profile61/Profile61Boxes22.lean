import Profile61Boxes21
import Profile61Rows0
import Profile61Rows1
import Profile61Rows10
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows18
import Profile61Rows19
import Profile61Rows20
import Profile61Rows22
import Profile61Rows25
import Profile61Rows26
import Profile61Rows34
import Profile61Rows35
import Profile61Rows38
import Profile61Rows7
import Profile61Rows8
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1980 : Tree := .branch 7 3 node1978 node1979
theorem valid1980 : node1980.valid ![1,3,1,1,2,0,0,0] ![5,3,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1978,valid1979⟩
def node1981 : Tree := .branch 4 2 node1971 node1980
theorem valid1981 : node1981.valid ![1,3,1,1,1,0,0,0] ![5,3,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1971,valid1980⟩
def node1982 : Tree := .branch 0 1 node1970 node1981
theorem valid1982 : node1982.valid ![0,3,1,1,1,0,0,0] ![5,3,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1970,valid1981⟩
def node1983 : Tree := (.bad r80)
theorem valid1983 : node1983.valid ![0,3,1,1,1,5,0,0] ![5,3,1,1,6,5,3,3]=true := by decide +kernel
def node1984 : Tree := .branch 5 5 node1982 node1983
theorem valid1984 : node1984.valid ![0,3,1,1,1,0,0,0] ![5,3,1,1,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1982,valid1983⟩
def node1985 : Tree := (.bad r75)
theorem valid1985 : node1985.valid ![0,3,1,1,1,0,4,0] ![5,3,1,1,6,5,4,3]=true := by decide +kernel
def node1986 : Tree := .branch 6 4 node1984 node1985
theorem valid1986 : node1986.valid ![0,3,1,1,1,0,0,0] ![5,3,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1984,valid1985⟩
def node1987 : Tree := .branch 4 1 node1969 node1986
theorem valid1987 : node1987.valid ![0,3,1,1,0,0,0,0] ![5,3,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1969,valid1986⟩
def node1988 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r1284))) (.bad r71)) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid1988 : node1988.valid ![0,4,1,1,0,0,0,0] ![0,4,1,1,0,5,4,3]=true := by decide +kernel
def node1989 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 3 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.bad r4)) (.bad r224))) (.bad r67))))
theorem valid1989 : node1989.valid ![1,4,1,1,0,0,0,0] ![5,4,1,1,0,0,4,3]=true := by decide +kernel
def node1990 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r1284))) (.bad r71)) (.bad r226))) (.bad r70)))
theorem valid1990 : node1990.valid ![1,4,1,1,0,1,0,0] ![1,4,1,1,0,5,3,2]=true := by decide +kernel
def node1991 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70)))
theorem valid1991 : node1991.valid ![2,4,1,1,0,1,0,0] ![2,4,1,1,0,4,3,2]=true := by decide +kernel
def node1992 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.branch 0 5 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r72))) (.branch 6 1 (.branch 7 1 .skip (.bad r227)) (.bad r1284))) (.bad r71)) (.bad r226))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r1284)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r6858)))) (.bad r70)))
theorem valid1992 : node1992.valid ![3,4,1,1,0,1,0,0] ![5,4,1,1,0,4,3,2]=true := by decide +kernel
def node1993 : Tree := .branch 0 3 node1991 node1992
theorem valid1993 : node1993.valid ![2,4,1,1,0,1,0,0] ![5,4,1,1,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1991,valid1992⟩
def node1994 : Tree := (.bad r3908)
theorem valid1994 : node1994.valid ![2,4,1,1,0,5,0,0] ![5,4,1,1,0,5,3,2]=true := by decide +kernel
def node1995 : Tree := .branch 5 5 node1993 node1994
theorem valid1995 : node1995.valid ![2,4,1,1,0,1,0,0] ![5,4,1,1,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1993,valid1994⟩
def node1996 : Tree := .branch 0 2 node1990 node1995
theorem valid1996 : node1996.valid ![1,4,1,1,0,1,0,0] ![5,4,1,1,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1990,valid1995⟩
def node1997 : Tree := (.bad r68)
theorem valid1997 : node1997.valid ![1,4,1,1,0,1,4,0] ![5,4,1,1,0,5,4,2]=true := by decide +kernel
def node1998 : Tree := .branch 6 4 node1996 node1997
theorem valid1998 : node1998.valid ![1,4,1,1,0,1,0,0] ![5,4,1,1,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1996,valid1997⟩
def node1999 : Tree := (.bad r225)
theorem valid1999 : node1999.valid ![1,4,1,1,0,1,0,3] ![5,4,1,1,0,5,4,3]=true := by decide +kernel
def node2000 : Tree := .branch 7 3 node1998 node1999
theorem valid2000 : node2000.valid ![1,4,1,1,0,1,0,0] ![5,4,1,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1998,valid1999⟩
def node2001 : Tree := .branch 5 1 node1989 node2000
theorem valid2001 : node2001.valid ![1,4,1,1,0,0,0,0] ![5,4,1,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1989,valid2000⟩
def node2002 : Tree := .branch 0 1 node1988 node2001
theorem valid2002 : node2002.valid ![0,4,1,1,0,0,0,0] ![5,4,1,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1988,valid2001⟩
def node2003 : Tree := (.branch 4 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r1286))) (.bad r78)) (.bad r1285))) (.bad r24)) (.bad r228))) (.branch 6 3 (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r1288))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r88))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1291))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r1070))) (.bad r234)) (.bad r1290))) (.bad r1069)) (.bad r1289))) (.bad r232)) (.bad r81)) (.bad r1287)))
theorem valid2003 : node2003.valid ![0,4,1,1,1,0,0,0] ![0,4,1,1,6,4,3,3]=true := by decide +kernel
def node2004 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r76))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r79))) (.bad r1286))) (.bad r78)) (.bad r1285))) (.bad r24)) (.bad r228))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1286)) (.bad r3909))) (.bad r78)) (.bad r1285))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1286))) (.branch 5 3 (.branch 7 1 .skip (.bad r229)) (.bad r3909))) (.bad r78)) (.bad r1285)))) (.bad r24)) (.bad r228))))
theorem valid2004 : node2004.valid ![1,4,1,1,1,0,0,0] ![5,4,1,1,1,4,3,3]=true := by decide +kernel
def node2005 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r1288))) (.bad r231))) (.branch 7 2 (.branch 5 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1291))) (.branch 4 5 (.branch 7 1 .skip (.bad r235)) (.bad r2842))) (.bad r234)) (.bad r1290))) (.bad r1069)) (.bad r1289)))
theorem valid2005 : node2005.valid ![1,4,1,1,2,0,0,0] ![1,4,1,1,6,3,2,2]=true := by decide +kernel
def node2006 : Tree := (.branch 0 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r3911))) (.bad r231)) (.bad r3910))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 2 .skip (.bad r3911))) (.branch 7 1 (.branch 5 3 .skip (.bad r85)) (.bad r1288))) (.bad r231)) (.bad r3910))))
theorem valid2006 : node2006.valid ![2,4,1,1,2,0,0,0] ![5,4,1,1,2,3,2,2]=true := by decide +kernel
def node2007 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r3912))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1071))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1291))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r235)) (.bad r1070)) (.bad r2842))) (.bad r234)) (.bad r1290))) (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r3912))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 4 6 .skip (.bad r5605))) (.bad r1071))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r1291))) (.branch 4 5 (.branch 6 1 (.branch 7 1 .skip (.bad r235)) (.bad r1070)) (.bad r2842))) (.bad r234)) (.bad r1290)))) (.bad r1069)) (.bad r1289))
theorem valid2007 : node2007.valid ![2,4,1,1,3,0,0,0] ![5,4,1,1,6,3,2,2]=true := by decide +kernel
def node2008 : Tree := .branch 4 3 node2006 node2007
theorem valid2008 : node2008.valid ![2,4,1,1,2,0,0,0] ![5,4,1,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2006,valid2007⟩
def node2009 : Tree := .branch 0 2 node2005 node2008
theorem valid2009 : node2009.valid ![1,4,1,1,2,0,0,0] ![5,4,1,1,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2005,valid2008⟩
def node2010 : Tree := (.bad r232)
theorem valid2010 : node2010.valid ![1,4,1,1,2,4,0,0] ![5,4,1,1,6,4,2,2]=true := by decide +kernel
def node2011 : Tree := .branch 5 4 node2009 node2010
theorem valid2011 : node2011.valid ![1,4,1,1,2,0,0,0] ![5,4,1,1,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2009,valid2010⟩
def node2012 : Tree := (.bad r81)
theorem valid2012 : node2012.valid ![1,4,1,1,2,0,0,3] ![5,4,1,1,6,4,2,3]=true := by decide +kernel
def node2013 : Tree := .branch 7 3 node2011 node2012
theorem valid2013 : node2013.valid ![1,4,1,1,2,0,0,0] ![5,4,1,1,6,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2011,valid2012⟩
def node2014 : Tree := (.bad r1287)
theorem valid2014 : node2014.valid ![1,4,1,1,2,0,3,0] ![5,4,1,1,6,4,3,3]=true := by decide +kernel
def node2015 : Tree := .branch 6 3 node2013 node2014
theorem valid2015 : node2015.valid ![1,4,1,1,2,0,0,0] ![5,4,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2013,valid2014⟩
def node2016 : Tree := .branch 4 2 node2004 node2015
theorem valid2016 : node2016.valid ![1,4,1,1,1,0,0,0] ![5,4,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2004,valid2015⟩
def node2017 : Tree := .branch 0 1 node2003 node2016
theorem valid2017 : node2017.valid ![0,4,1,1,1,0,0,0] ![5,4,1,1,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2003,valid2016⟩
def node2018 : Tree := (.bad r80)
theorem valid2018 : node2018.valid ![0,4,1,1,1,5,0,0] ![5,4,1,1,6,5,3,3]=true := by decide +kernel
def node2019 : Tree := .branch 5 5 node2017 node2018
theorem valid2019 : node2019.valid ![0,4,1,1,1,0,0,0] ![5,4,1,1,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2017,valid2018⟩
def node2020 : Tree := (.bad r75)
theorem valid2020 : node2020.valid ![0,4,1,1,1,0,4,0] ![5,4,1,1,6,5,4,3]=true := by decide +kernel
def node2021 : Tree := .branch 6 4 node2019 node2020
theorem valid2021 : node2021.valid ![0,4,1,1,1,0,0,0] ![5,4,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2019,valid2020⟩
def node2022 : Tree := .branch 4 1 node2002 node2021
theorem valid2022 : node2022.valid ![0,4,1,1,0,0,0,0] ![5,4,1,1,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2002,valid2021⟩
def node2023 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid2023 : node2023.valid ![0,5,1,1,0,0,0,0] ![0,5,1,1,0,4,4,3]=true := by decide +kernel
def node2024 : Tree := (.branch 7 3 (.branch 6 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1286)) (.bad r1507))) (.bad r78)) (.bad r1285))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r82))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r85))) (.bad r1509))) (.bad r231)) (.bad r1508))) (.branch 7 2 (.branch 5 3 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r234)) (.bad r1070)) (.bad r1291))) (.bad r1290))) (.branch 6 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r89)) (.bad r235))) (.bad r1071)) (.bad r1510))) (.bad r1069)) (.bad r1289))) (.bad r232)) (.bad r1287))) (.bad r75)) (.bad r1506))
theorem valid2024 : node2024.valid ![0,5,1,1,1,0,0,0] ![0,5,1,1,5,4,4,3]=true := by decide +kernel
def node2025 : Tree := .branch 4 1 node2023 node2024
theorem valid2025 : node2025.valid ![0,5,1,1,0,0,0,0] ![0,5,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2023,valid2024⟩
def node2026 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1706))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r1284)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r1707))) (.bad r225)))
theorem valid2026 : node2026.valid ![0,6,1,1,0,0,0,0] ![0,6,1,1,0,4,3,3]=true := by decide +kernel
def node2027 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 1 8 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.branch 7 3 (.branch 1 10 .skip (.branch 6 1 .skip (.bad r2505))) (.bad r2107))) (.bad r224))) (.bad r1503))) (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1504))) (.bad r1706))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r1284))) (.bad r1923))) (.bad r1707)) (.bad r1922))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1504)) (.bad r1706)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 5 4 .skip (.bad r2326))) (.bad r1923))) (.branch 7 1 (.branch 5 3 .skip (.branch 1 9 (.branch 5 4 .skip (.bad r1284)) (.bad r2325))) (.bad r2067))) (.bad r1707)) (.bad r1922))) (.bad r2066))) (.bad r225)))
theorem valid2027 : node2027.valid ![0,7,1,1,0,0,0,0] ![0,10,1,1,0,4,3,3]=true := by decide +kernel
def node2028 : Tree := .branch 1 7 node2026 node2027
theorem valid2028 : node2028.valid ![0,6,1,1,0,0,0,0] ![0,10,1,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2026,valid2027⟩
def node2029 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r1286))) (.branch 5 3 (.branch 7 1 .skip (.bad r229)) (.bad r1507))) (.bad r78)) (.bad r1285))) (.bad r228))) (.branch 6 3 (.branch 5 4 (.branch 5 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r231)) (.bad r1288)) (.bad r1509))) (.bad r1508))) (.branch 7 2 (.branch 7 1 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1710))) (.branch 5 2 (.branch 6 2 (.branch 4 5 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1070))) (.branch 5 1 (.branch 6 1 .skip (.bad r1291)) (.bad r1669))) (.bad r234)) (.bad r1290))) (.branch 4 4 (.branch 6 1 (.branch 5 2 .skip (.bad r89)) (.bad r1510)) (.bad r1711))) (.bad r1289))) (.bad r1709)) (.bad r232)) (.bad r1287)))
theorem valid2029 : node2029.valid ![0,6,1,1,1,0,0,0] ![0,6,1,1,5,4,3,2]=true := by decide +kernel
def node2030 : Tree := (.branch 1 8 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1925))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r229))) (.branch 6 1 (.branch 7 1 .skip (.bad r1286)) (.bad r1507))) (.bad r78)) (.bad r1285)))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1708)) (.bad r2069)))) (.branch 7 2 (.branch 7 1 (.branch 1 9 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1285)) (.bad r1507)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 5 3 .skip (.bad r2508))) (.bad r2329))) (.bad r2327))) (.branch 6 1 (.branch 5 2 .skip (.branch 1 9 (.branch 5 3 .skip (.bad r1286)) (.bad r2328))) (.bad r1925))) (.bad r2070))))
theorem valid2030 : node2030.valid ![0,7,1,1,1,0,0,0] ![0,10,1,1,1,3,2,2]=true := by decide +kernel
def node2031 : Tree := (.branch 5 3 (.branch 1 8 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1508)) (.bad r1883)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r230)) (.bad r1288))) (.bad r1509))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1290)) (.bad r1669)))) (.branch 4 4 (.branch 5 1 .skip (.bad r1885)) (.bad r1711))) (.branch 5 1 (.branch 7 1 (.branch 4 5 .skip (.bad r1291)) (.bad r1510)) (.bad r1710))) (.bad r1884))) (.branch 4 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 10 .skip (.branch 6 2 .skip (.bad r2331))) (.branch 6 2 (.branch 1 10 .skip (.bad r2509)) (.bad r1508))) (.bad r1883))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r2330))) (.branch 1 9 (.branch 6 1 .skip (.bad r1288)) (.bad r2332))) (.bad r230)) (.bad r1509))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 1 9 .skip (.bad r2333))) (.branch 4 4 (.branch 1 10 .skip (.bad r2511)) (.bad r1711))) (.branch 4 4 (.branch 7 1 .skip (.bad r1510)) (.bad r2109))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r1885)) (.bad r1710)) (.bad r2110))) (.bad r1884)) (.bad r2108)))) (.bad r1709))
theorem valid2031 : node2031.valid ![0,7,1,1,2,0,0,0] ![0,10,1,1,5,3,2,1]=true := by decide +kernel
def node2032 : Tree := (.bad r1926)
theorem valid2032 : node2032.valid ![0,7,1,1,2,0,0,2] ![0,10,1,1,5,3,2,2]=true := by decide +kernel
def node2033 : Tree := .branch 7 2 node2031 node2032
theorem valid2033 : node2033.valid ![0,7,1,1,2,0,0,0] ![0,10,1,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2031,valid2032⟩
def node2034 : Tree := .branch 4 2 node2030 node2033
theorem valid2034 : node2034.valid ![0,7,1,1,1,0,0,0] ![0,10,1,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2030,valid2033⟩
def node2035 : Tree := (.bad r1882)
theorem valid2035 : node2035.valid ![0,7,1,1,1,4,0,0] ![0,10,1,1,5,4,2,2]=true := by decide +kernel
def node2036 : Tree := .branch 5 4 node2034 node2035
theorem valid2036 : node2036.valid ![0,7,1,1,1,0,0,0] ![0,10,1,1,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2034,valid2035⟩
def node2037 : Tree := (.bad r1924)
theorem valid2037 : node2037.valid ![0,7,1,1,1,0,3,0] ![0,10,1,1,5,4,3,2]=true := by decide +kernel
def node2038 : Tree := .branch 6 3 node2036 node2037
theorem valid2038 : node2038.valid ![0,7,1,1,1,0,0,0] ![0,10,1,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2036,valid2037⟩
def node2039 : Tree := .branch 1 7 node2029 node2038
theorem valid2039 : node2039.valid ![0,6,1,1,1,0,0,0] ![0,10,1,1,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2029,valid2038⟩
def node2040 : Tree := (.bad r1506)
theorem valid2040 : node2040.valid ![0,6,1,1,1,0,0,3] ![0,10,1,1,5,4,3,3]=true := by decide +kernel
def node2041 : Tree := .branch 7 3 node2039 node2040
theorem valid2041 : node2041.valid ![0,6,1,1,1,0,0,0] ![0,10,1,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2039,valid2040⟩
def node2042 : Tree := .branch 4 1 node2028 node2041
theorem valid2042 : node2042.valid ![0,6,1,1,0,0,0,0] ![0,10,1,1,5,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2028,valid2041⟩
def node2043 : Tree := (.bad r1705)
theorem valid2043 : node2043.valid ![0,6,1,1,0,0,4,0] ![0,10,1,1,5,4,4,3]=true := by decide +kernel
def node2044 : Tree := .branch 6 4 node2042 node2043
theorem valid2044 : node2044.valid ![0,6,1,1,0,0,0,0] ![0,10,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2042,valid2043⟩
def node2045 : Tree := .branch 1 6 node2025 node2044
theorem valid2045 : node2045.valid ![0,5,1,1,0,0,0,0] ![0,10,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2025,valid2044⟩
def node2046 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r71)) (.bad r72)) (.bad r227))) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid2046 : node2046.valid ![1,5,1,1,0,0,0,0] ![1,5,1,1,0,4,4,3]=true := by decide +kernel
def node2047 : Tree := (.branch 6 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224))) (.bad r1503)))) (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r4031))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r1284)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72))) (.bad r227))) (.bad r70)) (.bad r4032))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 2 .skip (.bad r1504))) (.bad r4031))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r1284)))) (.branch 5 4 (.branch 6 1 .skip (.branch 0 4 (.branch 5 3 (.branch 6 2 .skip (.bad r69)) (.bad r72)) (.bad r5814))) (.bad r227))) (.bad r70)) (.bad r4032)))) (.bad r225))) (.bad r4030))
theorem valid2047 : node2047.valid ![2,5,1,1,0,0,0,0] ![5,5,1,1,0,4,4,3]=true := by decide +kernel
def node2048 : Tree := .branch 0 2 node2046 node2047
theorem valid2048 : node2048.valid ![1,5,1,1,0,0,0,0] ![5,5,1,1,0,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2046,valid2047⟩
def node2049 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r1286))) (.bad r1285))) (.bad r228))) (.branch 6 3 (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1509)) (.bad r2932))) (.bad r231)) (.bad r1508))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r1290))) (.branch 5 1 (.branch 4 5 .skip (.bad r1071)) (.bad r2934))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r1070))) (.bad r1291)) (.bad r1510))) (.bad r1069)) (.bad r1289)) (.bad r2933))) (.bad r1287)))
theorem valid2049 : node2049.valid ![1,5,1,1,1,0,0,0] ![1,5,1,1,5,3,3,2]=true := by decide +kernel
def node2050 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r74)))) (.branch 6 3 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 (.branch 7 2 .skip (.bad r78)) (.bad r229)) (.bad r1286))) (.bad r1285))) (.bad r228))) (.branch 5 1 (.branch 7 1 .skip (.branch 6 1 .skip (.branch 7 2 (.branch 6 3 .skip (.bad r74)) (.bad r4033)))) (.branch 6 3 (.branch 0 4 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r229))) (.branch 6 1 (.branch 7 1 .skip (.bad r1286)) (.bad r1507))) (.bad r78)) (.bad r1285))) (.branch 7 2 (.branch 0 5 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1285)) (.bad r1507)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r77)) (.bad r229))) (.bad r1286))) (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r1285)) (.bad r1507)))) (.branch 6 1 (.branch 5 3 .skip (.bad r1286)) (.bad r6993)))) (.bad r5816))) (.bad r228))))
theorem valid2050 : node2050.valid ![2,5,1,1,1,0,0,0] ![5,5,1,1,1,3,3,2]=true := by decide +kernel
def node2051 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r84))) (.branch 5 2 (.branch 7 1 .skip (.bad r1288)) (.bad r2932))) (.bad r231)) (.bad r1508))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1290)) (.bad r2842)))) (.branch 5 1 (.branch 4 5 .skip (.bad r1071)) (.bad r2934))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r1070))) (.bad r1291)) (.bad r1510))) (.bad r1069)) (.bad r1289)) (.bad r2933)))
theorem valid2051 : node2051.valid ![2,5,1,1,2,0,0,0] ![2,5,1,1,5,3,2,2]=true := by decide +kernel
def node2052 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 2 .skip (.branch 7 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r5817))) (.bad r1509))) (.branch 5 2 (.branch 7 1 .skip (.bad r1288)) (.bad r2932))) (.bad r231)) (.bad r1508))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r1290)) (.bad r2842)))) (.branch 5 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r1071)) (.bad r5820))) (.bad r2934))) (.branch 7 1 (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r233)) (.bad r1070)) (.bad r5818))) (.bad r1291)) (.bad r1510))) (.bad r1069)) (.bad r1289)) (.bad r2933)))
theorem valid2052 : node2052.valid ![3,5,1,1,2,0,0,0] ![5,5,1,1,5,3,2,2]=true := by decide +kernel
def node2053 : Tree := .branch 0 3 node2051 node2052
theorem valid2053 : node2053.valid ![2,5,1,1,2,0,0,0] ![5,5,1,1,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2051,valid2052⟩
def node2054 : Tree := (.bad r1287)
theorem valid2054 : node2054.valid ![2,5,1,1,2,0,3,0] ![5,5,1,1,5,3,3,2]=true := by decide +kernel
def node2055 : Tree := .branch 6 3 node2053 node2054
theorem valid2055 : node2055.valid ![2,5,1,1,2,0,0,0] ![5,5,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2053,valid2054⟩
def node2056 : Tree := .branch 4 2 node2050 node2055
theorem valid2056 : node2056.valid ![2,5,1,1,1,0,0,0] ![5,5,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2050,valid2055⟩
def node2057 : Tree := .branch 0 2 node2049 node2056
theorem valid2057 : node2057.valid ![1,5,1,1,1,0,0,0] ![5,5,1,1,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2049,valid2056⟩
def node2058 : Tree := (.bad r75)
theorem valid2058 : node2058.valid ![1,5,1,1,1,0,4,0] ![5,5,1,1,5,3,4,2]=true := by decide +kernel
def node2059 : Tree := .branch 6 4 node2057 node2058
theorem valid2059 : node2059.valid ![1,5,1,1,1,0,0,0] ![5,5,1,1,5,3,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2057,valid2058⟩
def node2060 : Tree := (.bad r2931)
theorem valid2060 : node2060.valid ![1,5,1,1,1,4,0,0] ![5,5,1,1,5,4,4,2]=true := by decide +kernel
def node2061 : Tree := .branch 5 4 node2059 node2060
theorem valid2061 : node2061.valid ![1,5,1,1,1,0,0,0] ![5,5,1,1,5,4,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid2059,valid2060⟩
def node2062 : Tree := (.bad r1506)
theorem valid2062 : node2062.valid ![1,5,1,1,1,0,0,3] ![5,5,1,1,5,4,4,3]=true := by decide +kernel
def node2063 : Tree := .branch 7 3 node2061 node2062
theorem valid2063 : node2063.valid ![1,5,1,1,1,0,0,0] ![5,5,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2061,valid2062⟩
def node2064 : Tree := .branch 4 1 node2048 node2063
theorem valid2064 : node2064.valid ![1,5,1,1,0,0,0,0] ![5,5,1,1,5,4,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2048,valid2063⟩
def node2065 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.bad r224))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r1706))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r1284)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r3084))) (.bad r1707))) (.bad r225)) (.bad r3083)))
theorem valid2065 : node2065.valid ![1,6,1,1,0,0,0,0] ![1,6,1,1,0,4,3,3]=true := by decide +kernel
def node2066 : Tree := (.branch 5 1 (.branch 7 1 .skip (.branch 6 3 (.branch 1 8 (.branch 6 1 .skip (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r67)) (.bad r224)))) (.branch 7 3 (.branch 6 1 .skip (.branch 6 2 (.branch 1 10 .skip (.branch 7 2 .skip (.bad r2505))) (.branch 7 2 (.branch 1 10 .skip (.bad r2506)) (.bad r224)))) (.bad r2107))) (.bad r1503))) (.branch 6 3 (.branch 7 3 (.branch 1 8 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1504)) (.bad r1706)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r1284))) (.bad r1923))) (.bad r1707)) (.bad r1922))) (.branch 5 2 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 10 .skip (.bad r2507)) (.bad r1504))) (.bad r1706))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 1 9 .skip (.bad r2326))) (.bad r1923))) (.branch 5 3 (.branch 7 1 .skip (.bad r2067)) (.bad r3325))) (.bad r1707)) (.bad r1922)))) (.bad r225)) (.bad r3083)))
theorem valid2066 : node2066.valid ![1,7,1,1,0,0,0,0] ![1,10,1,1,0,4,3,3]=true := by decide +kernel
def node2067 : Tree := .branch 1 7 node2065 node2066
theorem valid2067 : node2067.valid ![1,6,1,1,0,0,0,0] ![1,10,1,1,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid2065,valid2066⟩
def node2068 : Tree := (.branch 0 3 (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 1 7 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r67))) (.branch 6 1 (.branch 1 9 .skip (.branch 7 3 .skip (.bad r2107))) (.branch 7 3 (.branch 1 9 .skip (.bad r3420)) (.bad r67)))) (.bad r224))) (.bad r1503))) (.branch 1 9 (.branch 7 1 .skip (.branch 6 3 (.branch 0 4 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r2107)) (.bad r67))) (.bad r224))) (.branch 1 8 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.branch 0 5 (.branch 6 1 .skip (.bad r67)) (.bad r7083))) (.bad r224))) .skip)) (.bad r1503))) .skip))
theorem valid2068 : node2068.valid ![2,6,1,1,0,0,0,0] ![5,9,1,1,0,0,3,3]=true := by decide +kernel
def node2069 : Tree := (.branch 1 7 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r1504))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r226)) (.bad r1284)))) (.branch 6 1 (.branch 5 4 .skip (.bad r227)) (.bad r3084))) (.bad r1707))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r1504)) (.bad r1706)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 5 4 .skip (.bad r2326))) (.bad r1923))) (.branch 7 1 (.branch 5 3 .skip (.branch 1 8 (.branch 5 4 .skip (.bad r1284)) (.bad r3325))) (.bad r3084))) (.bad r1707)) (.bad r1922))))
theorem valid2069 : node2069.valid ![2,6,1,1,0,1,0,0] ![2,9,1,1,0,4,2,2]=true := by decide +kernel

end
end Profile61
