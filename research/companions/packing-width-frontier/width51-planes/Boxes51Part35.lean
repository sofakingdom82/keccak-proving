import Bounds51
import Boxes51Part34
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1428 : Tree 2893 209 := .branch 5 1 node1429 node1430
theorem node1428_ok : node1428.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0) 3 2) 2 3) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1429_ok,node1430_ok⟩

def node1431 : Tree 2893 209 := (.branch 0 3 (.branch 2 1 (.branch 5 1 .skip (.branch 0 1 (.branch 3 2 .skip (.bad 2514)) (.bad 2511))) (.branch 3 2 (.branch 2 3 (.branch 5 1 (.branch 0 1 .skip (.branch 2 2 .skip (.bad 2519))) (.bad 2512)) (.bad 2500)) (.bad 2503))) .skip)
theorem node1431_ok : node1431.valid bad endpoint (put (put (put lower 3 1) 10 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0) 3 2) 2 3)=true := by decide +kernel

def node1427 : Tree 2893 209 := .branch 1 9 node1428 node1431
theorem node1427_ok : node1427.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0) 3 2) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node1428_ok,node1431_ok⟩

def node1432 : Tree 2893 209 := (.branch 1 5 (.branch 5 1 (.branch 3 2 (.branch 0 5 .skip (.branch 1 4 .skip (.bad 2522))) (.branch 0 3 (.branch 1 4 .skip (.bad 2521)) (.branch 1 2 .skip (.bad 2523)))) (.bad 2491)) (.branch 0 1 (.branch 1 7 (.branch 3 2 (.branch 5 1 .skip (.bad 2491)) (.bad 2521)) (.bad 2500)) (.bad 2520)))
theorem node1432_ok : node1432.valid bad endpoint (put (put (put lower 3 1) 10 1) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0) 3 2)=true := by decide +kernel

def node1426 : Tree 2893 209 := .branch 2 4 node1427 node1432
theorem node1426_ok : node1426.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1427_ok,node1432_ok⟩

def node1433 : Tree 2893 209 := (.branch 2 4 (.branch 2 3 (.branch 1 9 (.branch 5 1 (.branch 1 1 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 2 2 .skip (.bad 2527)))) (.branch 1 7 (.branch 2 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2529))) (.branch 0 3 (.branch 0 2 (.branch 2 2 .skip (.bad 2524)) (.bad 2528)) (.bad 2528))) (.branch 0 1 (.branch 2 1 .skip (.bad 2525)) (.bad 2526))))) (.bad 2497)) (.bad 2478)) (.bad 2489)) (.bad 2489))
theorem node1433_ok : node1433.valid bad endpoint (put (put (put lower 3 1) 10 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0)=true := by decide +kernel

def node1425 : Tree 2893 209 := .branch 3 3 node1426 node1433
theorem node1425_ok : node1425.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1426_ok,node1433_ok⟩

def node1434 : Tree 2893 209 := (.branch 3 3 (.branch 2 4 (.branch 1 9 (.branch 5 1 (.branch 2 2 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 2 .skip (.bad 2532))) (.branch 1 1 .skip (.branch 1 7 (.branch 2 1 (.branch 1 6 .skip (.branch 0 2 .skip (.branch 3 2 .skip (.bad 2536)))) (.branch 3 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2537))) (.branch 0 3 (.branch 1 6 .skip (.bad 2534)) (.branch 1 4 .skip (.bad 2538))))) (.branch 2 1 (.branch 3 2 .skip (.bad 2532)) (.bad 2535))))) (.branch 0 5 (.branch 0 4 (.branch 2 1 (.branch 3 2 .skip (.bad 2532)) (.branch 0 1 (.branch 3 2 .skip (.bad 2534)) (.bad 2535))) .skip) .skip)) (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 1 6 (.branch 3 2 (.branch 0 1 .skip (.branch 2 3 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 2539))) (.branch 0 3 (.branch 1 5 .skip (.bad 2533)) (.branch 1 3 .skip (.bad 2540))))) (.bad 2531)) (.bad 2530)) (.bad 2530)) (.bad 2530)))) (.bad 2498)) (.bad 2480)) (.bad 2490)) (.bad 2496))
theorem node1434_ok : node1434.valid bad endpoint (put (put (put lower 3 1) 10 1) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0)=true := by decide +kernel

def node1424 : Tree 2893 209 := .branch 4 1 node1425 node1434
theorem node1424_ok : node1424.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1425_ok,node1434_ok⟩

def node1435 : Tree 2893 209 := (.bad 123)
theorem node1435_ok : node1435.valid bad endpoint (put (put (put lower 3 1) 10 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9)=true := by decide +kernel

def node1423 : Tree 2893 209 := .branch 12 1 node1424 node1435
theorem node1423_ok : node1423.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1424_ok,node1435_ok⟩

def node1436 : Tree 2893 209 := (.branch 0 3 (.branch 2 2 (.branch 4 1 (.branch 5 1 (.branch 0 2 (.branch 3 3 (.branch 12 1 (.branch 3 2 .skip (.branch 0 1 (.branch 2 1 .skip (.bad 2503)) (.bad 2541))) (.bad 123)) (.bad 2478)) .skip) (.bad 2482)) (.bad 2480)) (.bad 2502)) .skip)
theorem node1436_ok : node1436.valid bad endpoint (put (put (put lower 3 1) 10 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4)=true := by decide +kernel

def node1422 : Tree 2893 209 := .branch 1 10 node1423 node1436
theorem node1422_ok : node1422.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1423_ok,node1436_ok⟩

def node1437 : Tree 2893 209 := (.branch 1 5 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 12 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 2542))) (.bad 2501)) (.bad 123)) (.bad 2491)) (.bad 2490)) (.bad 2488)) (.bad 2501))
theorem node1437_ok : node1437.valid bad endpoint (put (put (put lower 3 1) 10 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0)=true := by decide +kernel

def node1421 : Tree 2893 209 := .branch 2 5 node1422 node1437
theorem node1421_ok : node1421.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1422_ok,node1437_ok⟩

def node1438 : Tree 2893 209 := (.branch 2 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 2 2 (.branch 12 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 (.branch 1 7 .skip (.branch 2 1 .skip (.bad 2543))) (.branch 1 7 (.branch 2 1 .skip (.bad 2544)) (.bad 2545))) (.bad 2483))) (.bad 123)) (.bad 2492)) (.bad 149)) (.bad 2499)) (.bad 2494)) (.bad 2492))
theorem node1438_ok : node1438.valid bad endpoint (put (put (put lower 3 1) 10 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3)=true := by decide +kernel

def node1420 : Tree 2893 209 := .branch 6 1 node1421 node1438
theorem node1420_ok : node1420.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1421_ok,node1438_ok⟩

def node1439 : Tree 2893 209 := (.branch 2 1 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 5 (.branch 12 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 2547))) (.bad 123)) (.branch 0 1 (.branch 1 6 (.branch 12 1 .skip (.bad 123)) (.bad 2479)) (.bad 2546))) (.bad 2494)) (.bad 2497)) (.bad 2496)) (.bad 2485))
theorem node1439_ok : node1439.valid bad endpoint (put (put (put lower 3 1) 10 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5)=true := by decide +kernel

def node1419 : Tree 2893 209 := .branch 3 4 node1420 node1439
theorem node1419_ok : node1419.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1420_ok,node1439_ok⟩

def node1440 : Tree 2893 209 := (.branch 2 7 (.branch 1 5 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 1 2 (.branch 12 1 (.branch 0 3 .skip (.branch 1 1 .skip (.bad 2548))) (.bad 123)) (.branch 0 1 (.branch 1 3 (.branch 12 1 .skip (.bad 123)) (.bad 2477)) (.bad 2549))) (.bad 2492)) (.bad 2491)) (.bad 2490)) (.bad 2488)) (.bad 2477)) (.bad 1210))
theorem node1440_ok : node1440.valid bad endpoint (put (put (put lower 3 1) 10 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0)=true := by decide +kernel

def node1418 : Tree 2893 209 := .branch 2 6 node1419 node1440
theorem node1418_ok : node1418.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1419_ok,node1440_ok⟩

def node1441 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 2484)) (.branch 1 6 .skip (.bad 2550)))) (.bad 123)) (.bad 155)) (.bad 145)) (.bad 162)) (.bad 2495)) (.bad 2487))
theorem node1441_ok : node1441.valid bad endpoint (put (put (put lower 3 1) 10 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1)=true := by decide +kernel

def node1417 : Tree 2893 209 := .branch 7 1 node1418 node1441
theorem node1417_ok : node1417.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1418_ok,node1441_ok⟩

def node1442 : Tree 2893 209 := (.bad 92)
theorem node1442_ok : node1442.valid bad endpoint (put (put (put lower 3 1) 10 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1)=true := by decide +kernel

def node1416 : Tree 2893 209 := .branch 6 2 node1417 node1442
theorem node1416_ok : node1416.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1417_ok,node1442_ok⟩

def node1443 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 2481)) (.branch 0 3 (.branch 1 6 .skip (.bad 2552)) (.bad 2551)))) (.bad 123)) (.bad 162)) (.bad 183)) (.bad 182)) (.bad 59)) (.bad 2493)) (.bad 2486))
theorem node1443_ok : node1443.valid bad endpoint (put (put (put lower 3 1) 10 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0)=true := by decide +kernel

def node1415 : Tree 2893 209 := .branch 4 2 node1416 node1443
theorem node1415_ok : node1415.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1416_ok,node1443_ok⟩

def node1444 : Tree 2893 209 := (.bad 122)
theorem node1444_ok : node1444.valid bad endpoint (put (put (put lower 3 1) 10 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0)=true := by decide +kernel

def node1414 : Tree 2893 209 := .branch 11 1 node1415 node1444
theorem node1414_ok : node1414.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1415_ok,node1444_ok⟩

def node1445 : Tree 2893 209 := (.bad 1236)
theorem node1445_ok : node1445.valid bad endpoint (put (put (put lower 3 1) 10 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0)=true := by decide +kernel

def node1413 : Tree 2893 209 := .branch 9 1 node1414 node1445
theorem node1413_ok : node1413.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1414_ok,node1445_ok⟩

def node1446 : Tree 2893 209 := (.bad 1233)
theorem node1446_ok : node1446.valid bad endpoint (put (put (put lower 3 1) 10 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1)=true := by decide +kernel

def node1412 : Tree 2893 209 := .branch 8 1 node1413 node1446
theorem node1412_ok : node1412.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node1413_ok,node1446_ok⟩

def node720 : Tree 2893 209 := .branch 10 1 node721 node1412
theorem node720_ok : node720.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node721_ok,node1412_ok⟩

def node1469 : Tree 2893 209 := (.branch 1 1 .skip (.branch 1 9 (.branch 2 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 1 2 .skip (.branch 1 5 .skip (.branch 1 7 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 3 2 .skip (.bad 2582)))) (.branch 3 2 .skip (.branch 0 4 (.branch 1 6 .skip (.bad 2584)) (.bad 2583)))))) (.branch 2 2 (.branch 3 2 (.branch 0 5 .skip .skip) (.branch 1 8 (.branch 0 3 .skip (.bad 2585)) (.branch 0 1 .skip (.bad 2586)))) (.branch 0 5 (.branch 3 2 (.branch 1 8 (.branch 0 4 .skip (.bad 2587)) (.branch 0 2 .skip (.bad 2588))) (.bad 2584)) .skip)))))) (.branch 0 3 (.branch 3 2 (.branch 2 2 .skip (.bad 2581)) (.branch 0 2 (.branch 2 1 .skip (.bad 2589)) (.bad 2590))) .skip)))
theorem node1469_ok : node1469.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2) 4 0) 5 2) 6 0)=true := by decide +kernel

def node1470 : Tree 2893 209 := (.branch 1 1 .skip (.branch 3 2 (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 2 2 .skip (.bad 2595)))) (.branch 1 7 (.branch 2 1 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 2598))) (.branch 0 3 (.branch 0 2 (.branch 2 2 .skip (.bad 2591)) (.bad 2597)) (.bad 2597))) (.branch 0 1 (.branch 1 9 (.branch 2 1 .skip (.bad 2592)) (.bad 2559)) (.bad 2596)))) (.branch 1 9 (.branch 1 8 (.branch 2 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2594)) (.bad 2599))) (.bad 2593)) (.bad 2594)) (.bad 2594))))
theorem node1470_ok : node1470.valid bad endpoint (put (put (put lower 3 1) 5 2) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2) 4 0) 5 2)=true := by decide +kernel

def node1468 : Tree 2893 209 := .branch 6 1 node1469 node1470
theorem node1468_ok : node1468.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2) 4 0) 5 2)=true := Bool.and_eq_true_iff.mpr ⟨node1469_ok,node1470_ok⟩

def node1471 : Tree 2893 209 := (.branch 1 9 (.branch 1 8 (.branch 6 1 (.branch 1 1 .skip (.branch 3 2 (.branch 2 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 2603)))) (.branch 1 7 (.branch 1 2 .skip (.branch 1 6 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 2 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 2605))) (.branch 1 4 .skip (.bad 2606))))) (.branch 0 1 (.branch 2 2 .skip (.bad 2600)) (.bad 2604)))) (.branch 0 1 (.branch 2 2 .skip (.bad 2600)) (.bad 2604)))) (.branch 1 2 .skip (.branch 1 7 (.branch 1 6 (.branch 2 2 (.branch 0 5 (.branch 0 1 .skip (.branch 2 1 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 2608))) (.branch 1 4 .skip (.bad 2609)))) (.branch 1 3 .skip (.branch 1 4 (.branch 2 1 .skip (.bad 2610)) (.bad 2607)))) (.bad 2601)) (.bad 2602)) (.bad 2602))))) (.bad 1240)) (.bad 1237)) (.bad 1237))
theorem node1471_ok : node1471.valid bad endpoint (put (put (put lower 3 1) 5 2) 5 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2) 4 0)=true := by decide +kernel

def node1467 : Tree 2893 209 := .branch 5 3 node1468 node1471
theorem node1467_ok : node1467.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2) 4 0)=true := Bool.and_eq_true_iff.mpr ⟨node1468_ok,node1471_ok⟩

def node1473 : Tree 2893 209 := (.branch 5 3 (.branch 6 1 (.branch 1 1 .skip (.branch 1 8 (.branch 1 7 (.branch 2 2 (.branch 3 2 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 2 1 .skip (.bad 2618))))) (.branch 1 2 .skip (.branch 1 6 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 1 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 2621))) (.branch 1 4 .skip (.bad 2622))))) (.branch 0 1 (.branch 2 1 .skip (.bad 2620)) (.bad 2619))))) (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 3 2 .skip (.bad 2626)))) (.branch 0 1 (.branch 3 2 .skip (.bad 2625)) (.branch 1 5 (.branch 0 5 (.branch 3 2 .skip (.bad 2625)) (.bad 2624)) (.bad 2623))))) (.branch 0 5 (.branch 2 1 (.branch 0 1 .skip (.branch 3 2 .skip (.bad 2619))) (.bad 2612)) .skip)) (.branch 0 3 (.branch 2 1 (.branch 3 2 .skip (.bad 2613)) (.bad 2612)) (.bad 2617)))) (.bad 2575)) (.branch 2 1 (.branch 3 2 (.branch 1 4 (.branch 6 1 .skip (.bad 878)) (.branch 0 3 (.branch 1 6 (.branch 6 1 .skip (.bad 878)) (.bad 2614)) (.bad 2627))) (.bad 2616)) (.bad 2615)))
theorem node1473_ok : node1473.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 9 0) 10 0) 11 0) 6 1) 8 0) 4 3) 4 2) 2 10) 2 9) 2 8) 2 7) 2 6) 7 0) 4 1) 1 9) 2 5) 12 0) 2 2) 3 2) 1 8)=true := by decide +kernel
end Exhaustive51
