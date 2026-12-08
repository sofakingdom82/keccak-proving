import Bounds51
import Boxes51Part32
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1314 : Tree 2893 209 := .branch 3 4 node1315 node1342
theorem node1314_ok : node1314.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1315_ok,node1342_ok⟩

def node1343 : Tree 2893 209 := (.bad 1229)
theorem node1343_ok : node1343.valid bad endpoint (put (put (put lower 3 1) 6 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0)=true := by decide +kernel

def node1313 : Tree 2893 209 := .branch 8 1 node1314 node1343
theorem node1313_ok : node1313.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1314_ok,node1343_ok⟩

def node1344 : Tree 2893 209 := (.bad 1228)
theorem node1344_ok : node1344.valid bad endpoint (put (put (put lower 3 1) 6 2) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1)=true := by decide +kernel

def node1312 : Tree 2893 209 := .branch 7 1 node1313 node1344
theorem node1312_ok : node1312.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1313_ok,node1344_ok⟩

def node1345 : Tree 2893 209 := (.bad 1246)
theorem node1345_ok : node1345.valid bad endpoint (put (put (put lower 3 1) 6 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9)=true := by decide +kernel

def node1311 : Tree 2893 209 := .branch 4 2 node1312 node1345
theorem node1311_ok : node1311.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node1312_ok,node1345_ok⟩

def node725 : Tree 2893 209 := .branch 6 2 node726 node1311
theorem node725_ok : node725.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10) 2 9)=true := Bool.and_eq_true_iff.mpr ⟨node726_ok,node1311_ok⟩

def node1346 : Tree 2893 209 := (.branch 3 2 (.branch 6 1 (.branch 4 2 (.branch 1 5 (.branch 7 1 (.branch 8 1 (.branch 1 4 (.branch 0 5 (.branch 9 2 (.branch 5 1 (.branch 4 1 (.branch 9 1 (.branch 1 3 (.branch 0 2 .skip (.branch 1 2 (.branch 0 4 .skip (.branch 1 1 .skip (.row 189))) (.branch 0 3 (.row 188) (.bad 2400)))) (.branch 0 1 (.row 187) (.bad 2401))) (.bad 1235)) (.branch 0 2 (.branch 1 1 (.branch 9 1 (.branch 0 1 .skip (.row 190)) (.bad 1315)) (.bad 2349)) (.bad 2399))) (.branch 0 1 (.branch 1 1 (.branch 4 1 (.branch 9 1 (.row 191) (.bad 1314)) (.bad 2336)) (.bad 755)) (.bad 2345))) (.bad 46)) (.bad 1256)) (.bad 1257)) (.bad 22)) (.bad 1230)) (.bad 1257)) (.bad 1245)) (.bad 1224)) (.bad 1214))
theorem node1346_ok : node1346.valid bad endpoint (put (put lower 3 1) 2 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10)=true := by decide +kernel

def node724 : Tree 2893 209 := .branch 2 10 node725 node1346
theorem node724_ok : node724.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0) 2 10)=true := Bool.and_eq_true_iff.mpr ⟨node725_ok,node1346_ok⟩

def node1347 : Tree 2893 209 := (.branch 3 2 (.branch 4 1 (.branch 6 1 (.branch 1 5 (.branch 1 2 (.branch 5 1 (.branch 7 1 (.branch 8 1 (.branch 0 5 (.branch 0 4 (.branch 9 1 (.branch 1 1 (.branch 0 3 .skip (.row 192)) (.branch 0 1 .skip (.branch 0 2 (.row 193) (.bad 2402)))) (.bad 1235)) (.bad 1254)) (.bad 1254)) (.bad 22)) (.bad 1230)) (.bad 1219)) (.bad 1255)) (.bad 1255)) (.bad 1224)) (.bad 11)) (.bad 1214))
theorem node1347_ok : node1347.valid bad endpoint (put (put lower 3 1) 2 11) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0)=true := by decide +kernel

def node723 : Tree 2893 209 := .branch 2 11 node724 node1347
theorem node723_ok : node723.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node724_ok,node1347_ok⟩

def node1362 : Tree 2893 209 := (.branch 2 1 (.branch 1 8 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 0 1 .skip (.branch 3 2 .skip (.bad 2416)))) (.branch 2 3 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 2 .skip (.bad 2417))) (.branch 1 1 .skip (.branch 1 7 (.branch 2 2 (.branch 1 6 .skip (.branch 0 2 .skip (.branch 3 2 .skip (.bad 2420)))) (.branch 3 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2421))) (.branch 0 3 (.branch 1 6 .skip (.bad 2418)) (.branch 1 4 .skip (.bad 2422))))) (.branch 2 2 (.branch 3 2 .skip (.bad 2417)) (.bad 2419))))) (.branch 0 5 (.branch 0 4 (.branch 2 2 (.branch 3 2 .skip (.bad 2417)) (.branch 0 1 (.branch 3 2 .skip (.bad 2418)) (.bad 2419))) .skip) .skip)) (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 3 2 (.branch 0 1 .skip (.branch 2 4 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 2423))) (.branch 0 3 (.branch 1 5 .skip (.bad 2415)) (.branch 1 3 .skip (.bad 2424))))) (.bad 2410)) (.bad 2414)) (.bad 2414)) (.bad 2414)))))
theorem node1362_ok : node1362.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2) 1 9) 1 8) 9 0) 4 0)=true := by decide +kernel

def node1363 : Tree 2893 209 := (.branch 2 2 (.branch 3 2 (.branch 1 1 .skip (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 1 .skip (.bad 2425))) (.branch 1 7 (.branch 2 1 .skip (.bad 2427)) (.bad 2426))) (.bad 2406)))) (.bad 2411)) (.bad 2413))
theorem node1363_ok : node1363.valid bad endpoint (put (put (put lower 3 1) 12 1) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2) 1 9) 1 8) 9 0)=true := by decide +kernel

def node1361 : Tree 2893 209 := .branch 4 1 node1362 node1363
theorem node1361_ok : node1361.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2) 1 9) 1 8) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1362_ok,node1363_ok⟩

def node1364 : Tree 2893 209 := (.bad 117)
theorem node1364_ok : node1364.valid bad endpoint (put (put (put lower 3 1) 12 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2) 1 9) 1 8)=true := by decide +kernel

def node1360 : Tree 2893 209 := .branch 9 1 node1361 node1364
theorem node1360_ok : node1360.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1361_ok,node1364_ok⟩

def node1365 : Tree 2893 209 := (.branch 0 3 (.branch 2 1 (.branch 4 1 (.branch 9 1 (.branch 0 1 .skip (.branch 3 2 .skip (.bad 2416))) (.bad 117)) (.bad 2406)) (.bad 2403)) .skip)
theorem node1365_ok : node1365.valid bad endpoint (put (put (put lower 3 1) 12 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2) 1 9)=true := by decide +kernel

def node1359 : Tree 2893 209 := .branch 1 9 node1360 node1365
theorem node1359_ok : node1359.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1360_ok,node1365_ok⟩

def node1366 : Tree 2893 209 := (.branch 0 3 (.branch 2 1 (.branch 3 2 (.branch 4 1 (.branch 9 1 .skip (.bad 117)) (.bad 2406)) (.bad 2404)) (.bad 2403)) .skip)
theorem node1366_ok : node1366.valid bad endpoint (put (put (put lower 3 1) 12 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2)=true := by decide +kernel

def node1358 : Tree 2893 209 := .branch 1 10 node1359 node1366
theorem node1358_ok : node1358.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1359_ok,node1366_ok⟩

def node1367 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 9 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 2405)) (.branch 0 3 (.branch 1 6 .skip (.bad 2429)) (.bad 2428)))) (.bad 117)) (.bad 2411)) (.bad 2408))
theorem node1367_ok : node1367.valid bad endpoint (put (put (put lower 3 1) 12 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0)=true := by decide +kernel

def node1357 : Tree 2893 209 := .branch 3 3 node1358 node1367
theorem node1357_ok : node1357.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1358_ok,node1367_ok⟩

def node1368 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 4 1 (.branch 9 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 2407)) (.branch 1 6 .skip (.bad 2430)))) (.bad 117)) (.bad 1157)) (.bad 2412)) (.bad 2409))
theorem node1368_ok : node1368.valid bad endpoint (put (put (put lower 3 1) 12 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1)=true := by decide +kernel

def node1356 : Tree 2893 209 := .branch 5 1 node1357 node1368
theorem node1356_ok : node1356.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node1357_ok,node1368_ok⟩

def node1369 : Tree 2893 209 := (.bad 117)
theorem node1369_ok : node1369.valid bad endpoint (put (put (put lower 3 1) 12 1) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4)=true := by decide +kernel

def node1355 : Tree 2893 209 := .branch 9 2 node1356 node1369
theorem node1355_ok : node1355.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1356_ok,node1369_ok⟩

def node1370 : Tree 2893 209 := (.bad 1212)
theorem node1370_ok : node1370.valid bad endpoint (put (put (put lower 3 1) 12 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3)=true := by decide +kernel

def node1354 : Tree 2893 209 := .branch 2 5 node1355 node1370
theorem node1354_ok : node1354.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1355_ok,node1370_ok⟩

def node1371 : Tree 2893 209 := (.bad 49)
theorem node1371_ok : node1371.valid bad endpoint (put (put (put lower 3 1) 12 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0)=true := by decide +kernel

def node1353 : Tree 2893 209 := .branch 3 4 node1354 node1371
theorem node1353_ok : node1353.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1354_ok,node1371_ok⟩

def node1372 : Tree 2893 209 := (.bad 109)
theorem node1372_ok : node1372.valid bad endpoint (put (put (put lower 3 1) 12 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0)=true := by decide +kernel

def node1352 : Tree 2893 209 := .branch 8 1 node1353 node1372
theorem node1352_ok : node1352.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1353_ok,node1372_ok⟩

def node1373 : Tree 2893 209 := (.bad 1232)
theorem node1373_ok : node1373.valid bad endpoint (put (put (put lower 3 1) 12 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5)=true := by decide +kernel

def node1351 : Tree 2893 209 := .branch 7 1 node1352 node1373
theorem node1351_ok : node1351.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1352_ok,node1373_ok⟩

def node1374 : Tree 2893 209 := (.bad 1212)
theorem node1374_ok : node1374.valid bad endpoint (put (put (put lower 3 1) 12 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1)=true := by decide +kernel

def node1350 : Tree 2893 209 := .branch 2 6 node1351 node1374
theorem node1350_ok : node1350.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1351_ok,node1374_ok⟩

def node1375 : Tree 2893 209 := (.bad 1248)
theorem node1375_ok : node1375.valid bad endpoint (put (put (put lower 3 1) 12 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0)=true := by decide +kernel

def node1349 : Tree 2893 209 := .branch 4 2 node1350 node1375
theorem node1349_ok : node1349.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1350_ok,node1375_ok⟩

def node1376 : Tree 2893 209 := (.bad 1226)
theorem node1376_ok : node1376.valid bad endpoint (put (put (put lower 3 1) 12 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0)=true := by decide +kernel
end Exhaustive51
