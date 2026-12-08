import Bounds51
import Boxes51Part33
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node1348 : Tree 2893 209 := .branch 6 1 node1349 node1376
theorem node1348_ok : node1348.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node1349_ok,node1376_ok⟩

def node722 : Tree 2893 209 := .branch 12 1 node723 node1348
theorem node722_ok : node722.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node723_ok,node1348_ok⟩

def node1394 : Tree 2893 209 := (.branch 1 1 .skip (.branch 0 1 (.branch 2 1 .skip (.branch 3 2 .skip (.branch 4 1 .skip (.bad 2449)))) (.branch 1 7 (.branch 3 2 (.branch 1 6 .skip (.branch 2 1 .skip (.branch 0 2 .skip (.branch 4 1 .skip (.bad 2450))))) (.branch 4 1 (.branch 0 5 .skip (.branch 1 6 .skip (.branch 2 1 .skip (.bad 2451)))) (.branch 1 4 .skip (.branch 0 3 (.branch 2 1 .skip (.bad 2449)) (.branch 1 5 (.branch 2 1 .skip (.bad 2449)) (.bad 2452)))))) (.branch 2 1 (.branch 3 2 (.branch 0 5 .skip .skip) (.branch 4 1 .skip (.bad 2454))) (.branch 3 2 (.branch 4 1 .skip (.bad 2448)) (.bad 2453))))))
theorem node1394_ok : node1394.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3) 12 0) 3 2) 1 7) 2 1)=true := by decide +kernel

def node1395 : Tree 2893 209 := (.branch 2 3 (.branch 3 2 (.branch 4 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 2457)))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2456)) (.bad 2458)))) (.branch 4 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 2455)) (.branch 1 5 .skip (.bad 2459)))) (.bad 2449))) (.branch 1 1 .skip (.branch 4 1 (.branch 1 2 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 1 3 .skip (.branch 3 2 .skip (.bad 2463)))) (.branch 0 1 (.branch 3 2 .skip (.bad 2461)) (.branch 1 6 (.branch 0 5 (.branch 3 2 .skip (.bad 2461)) (.bad 2462)) (.bad 2460))))) (.bad 2442))))
theorem node1395_ok : node1395.valid bad endpoint (put (put (put lower 3 1) 11 1) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3) 12 0) 3 2) 1 7)=true := by decide +kernel

def node1393 : Tree 2893 209 := .branch 2 2 node1394 node1395
theorem node1393_ok : node1393.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3) 12 0) 3 2) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node1394_ok,node1395_ok⟩

def node1396 : Tree 2893 209 := (.branch 0 5 (.branch 0 4 (.branch 2 1 (.branch 4 1 .skip (.branch 0 1 (.branch 3 2 .skip (.bad 2454)) (.bad 2464))) (.branch 2 2 (.branch 3 2 (.branch 4 1 .skip (.bad 2448)) (.branch 0 1 (.branch 4 1 .skip (.bad 2449)) (.bad 2453))) (.bad 2445))) .skip) .skip)
theorem node1396_ok : node1396.valid bad endpoint (put (put (put lower 3 1) 11 1) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3) 12 0) 3 2)=true := by decide +kernel

def node1392 : Tree 2893 209 := .branch 1 8 node1393 node1396
theorem node1392_ok : node1392.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3) 12 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node1393_ok,node1396_ok⟩

def node1397 : Tree 2893 209 := (.branch 2 2 (.branch 4 1 (.branch 1 4 .skip (.branch 1 5 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 2466))) (.branch 0 5 (.branch 1 7 (.branch 2 1 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 2465))) (.branch 0 1 .skip (.bad 2468))) (.bad 2432)) (.bad 2467)))) (.bad 2441)) (.bad 2440))
theorem node1397_ok : node1397.valid bad endpoint (put (put (put lower 3 1) 11 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3) 12 0)=true := by decide +kernel

def node1391 : Tree 2893 209 := .branch 3 3 node1392 node1397
theorem node1391_ok : node1391.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node1392_ok,node1397_ok⟩

def node1398 : Tree 2893 209 := (.bad 127)
theorem node1398_ok : node1398.valid bad endpoint (put (put (put lower 3 1) 11 1) 12 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3)=true := by decide +kernel

def node1390 : Tree 2893 209 := .branch 12 1 node1391 node1398
theorem node1390_ok : node1390.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4) 2 3)=true := Bool.and_eq_true_iff.mpr ⟨node1391_ok,node1398_ok⟩

def node1399 : Tree 2893 209 := (.branch 3 2 (.branch 4 1 (.branch 1 4 (.branch 12 1 .skip (.bad 127)) (.branch 0 3 (.branch 1 5 (.branch 12 1 .skip (.bad 127)) (.bad 2447)) (.bad 2469))) (.bad 2442)) (.bad 2437))
theorem node1399_ok : node1399.valid bad endpoint (put (put (put lower 3 1) 11 1) 2 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4)=true := by decide +kernel

def node1389 : Tree 2893 209 := .branch 2 4 node1390 node1399
theorem node1389_ok : node1389.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8) 2 4)=true := Bool.and_eq_true_iff.mpr ⟨node1390_ok,node1399_ok⟩

def node1400 : Tree 2893 209 := (.branch 1 4 (.branch 3 2 (.branch 4 1 (.branch 12 1 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 2470))) (.bad 127)) (.bad 2442)) (.bad 2437)) (.bad 2446))
theorem node1400_ok : node1400.valid bad endpoint (put (put (put lower 3 1) 11 1) 2 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8)=true := by decide +kernel

def node1388 : Tree 2893 209 := .branch 2 5 node1389 node1400
theorem node1388_ok : node1388.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node1389_ok,node1400_ok⟩

def node1401 : Tree 2893 209 := (.branch 0 3 (.branch 2 3 (.branch 3 2 (.branch 2 2 (.branch 12 1 (.branch 4 1 .skip (.branch 0 1 (.branch 2 1 .skip (.bad 2448)) (.bad 2464))) (.bad 127)) (.bad 2445)) (.bad 2431)) (.bad 2445)) .skip)
theorem node1401_ok : node1401.valid bad endpoint (put (put (put lower 3 1) 11 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0)=true := by decide +kernel

def node1387 : Tree 2893 209 := .branch 1 9 node1388 node1401
theorem node1387_ok : node1387.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node1388_ok,node1401_ok⟩

def node1402 : Tree 2893 209 := (.branch 2 3 (.branch 3 2 (.branch 4 1 (.branch 2 2 (.branch 12 1 (.branch 1 5 .skip (.branch 1 6 (.branch 0 3 .skip (.branch 2 1 .skip (.bad 2472))) (.branch 0 5 (.branch 1 8 (.branch 2 1 (.branch 0 2 .skip (.branch 1 7 .skip (.bad 2471))) (.branch 0 1 .skip (.bad 2474))) (.bad 2434)) (.bad 2473)))) (.bad 127)) (.bad 2444)) (.bad 2443)) (.bad 2438)) (.bad 2444))
theorem node1402_ok : node1402.valid bad endpoint (put (put (put lower 3 1) 11 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9)=true := by decide +kernel

def node1386 : Tree 2893 209 := .branch 5 1 node1387 node1402
theorem node1386_ok : node1386.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node1387_ok,node1402_ok⟩

def node1403 : Tree 2893 209 := (.branch 0 3 (.branch 2 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 0 2 (.branch 2 2 (.branch 12 1 (.branch 0 1 .skip (.branch 2 1 .skip (.bad 2475))) (.bad 127)) (.bad 2445)) .skip) (.bad 2434)) (.bad 2433)) (.bad 2431)) (.bad 2445)) .skip)
theorem node1403_ok : node1403.valid bad endpoint (put (put (put lower 3 1) 11 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0)=true := by decide +kernel

def node1385 : Tree 2893 209 := .branch 1 10 node1386 node1403
theorem node1385_ok : node1385.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node1386_ok,node1403_ok⟩

def node1404 : Tree 2893 209 := (.branch 2 1 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 2435)) (.branch 1 6 .skip (.bad 2476)))) (.bad 127)) (.bad 1011)) (.bad 1007)) (.bad 2439)) (.bad 2436))
theorem node1404_ok : node1404.valid bad endpoint (put (put (put lower 3 1) 11 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3)=true := by decide +kernel

def node1384 : Tree 2893 209 := .branch 6 1 node1385 node1404
theorem node1384_ok : node1384.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node1385_ok,node1404_ok⟩

def node1405 : Tree 2893 209 := (.bad 48)
theorem node1405_ok : node1405.valid bad endpoint (put (put (put lower 3 1) 11 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1)=true := by decide +kernel

def node1383 : Tree 2893 209 := .branch 3 4 node1384 node1405
theorem node1383_ok : node1383.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node1384_ok,node1405_ok⟩

def node1406 : Tree 2893 209 := (.bad 93)
theorem node1406_ok : node1406.valid bad endpoint (put (put (put lower 3 1) 11 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0)=true := by decide +kernel

def node1382 : Tree 2893 209 := .branch 6 2 node1383 node1406
theorem node1382_ok : node1382.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node1383_ok,node1406_ok⟩

def node1407 : Tree 2893 209 := (.bad 116)
theorem node1407_ok : node1407.valid bad endpoint (put (put (put lower 3 1) 11 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0)=true := by decide +kernel

def node1381 : Tree 2893 209 := .branch 9 1 node1382 node1407
theorem node1381_ok : node1381.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node1382_ok,node1407_ok⟩

def node1408 : Tree 2893 209 := (.bad 1234)
theorem node1408_ok : node1408.valid bad endpoint (put (put (put lower 3 1) 11 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0)=true := by decide +kernel

def node1380 : Tree 2893 209 := .branch 8 1 node1381 node1408
theorem node1380_ok : node1380.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node1381_ok,node1408_ok⟩

def node1409 : Tree 2893 209 := (.bad 1231)
theorem node1409_ok : node1409.valid bad endpoint (put (put (put lower 3 1) 11 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5)=true := by decide +kernel

def node1379 : Tree 2893 209 := .branch 7 1 node1380 node1409
theorem node1379_ok : node1379.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1) 2 5)=true := Bool.and_eq_true_iff.mpr ⟨node1380_ok,node1409_ok⟩

def node1410 : Tree 2893 209 := (.bad 1211)
theorem node1410_ok : node1410.valid bad endpoint (put (put (put lower 3 1) 11 1) 2 6) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1)=true := by decide +kernel

def node1378 : Tree 2893 209 := .branch 2 6 node1379 node1410
theorem node1378_ok : node1378.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node1379_ok,node1410_ok⟩

def node1411 : Tree 2893 209 := (.bad 1247)
theorem node1411_ok : node1411.valid bad endpoint (put (put (put lower 3 1) 11 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0)=true := by decide +kernel

def node1377 : Tree 2893 209 := .branch 4 2 node1378 node1411
theorem node1377_ok : node1377.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node1378_ok,node1411_ok⟩

def node721 : Tree 2893 209 := .branch 11 1 node722 node1377
theorem node721_ok : node721.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node722_ok,node1377_ok⟩

def node1429 : Tree 2893 209 := (.branch 2 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 8 (.branch 2 2 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 0 4 .skip (.branch 3 2 .skip (.bad 2504))))) (.branch 1 1 .skip (.branch 1 7 (.branch 3 2 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 2 3 .skip (.bad 2505))))) (.branch 1 2 .skip (.branch 1 6 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 3 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 2508))) (.branch 1 4 .skip (.bad 2509))))) (.branch 0 1 (.branch 2 3 .skip (.bad 2507)) (.bad 2506))))) (.branch 0 5 (.branch 3 2 (.branch 2 3 .skip (.bad 2500)) (.branch 0 1 (.branch 2 3 .skip (.bad 2507)) (.bad 2506))) .skip)))) (.branch 2 3 (.branch 3 2 (.branch 0 3 .skip (.branch 2 2 .skip (.bad 2510))) (.bad 2503)) (.bad 2500))))
theorem node1429_ok : node1429.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0) 3 2) 2 3) 1 8) 5 0)=true := by decide +kernel

def node1430 : Tree 2893 209 := (.branch 3 2 (.branch 2 3 (.branch 1 8 (.branch 2 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 4 .skip (.branch 1 7 (.branch 0 3 (.branch 1 6 .skip (.branch 2 2 .skip (.bad 2513))) (.branch 1 6 (.branch 2 2 .skip (.bad 2517)) (.bad 2516))) (.bad 2512)))) (.branch 0 1 (.branch 2 1 .skip (.bad 2512)) (.bad 2511))) (.bad 2491)) (.branch 2 1 (.branch 1 1 .skip (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 2514)) (.bad 2518)))) (.bad 2515)))
theorem node1430_ok : node1430.valid bad endpoint (put (put (put lower 3 1) 10 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 5 3) 8 1) 6 2) 13 0) 4 4) 2 12) 7 1) 2 11) 3 4) 5 1) 8 0) 9 0) 11 0) 4 1) 6 1) 7 0) 2 5) 3 3) 6 0) 2 4) 1 9) 12 0) 4 0) 3 2) 2 3) 1 8)=true := by decide +kernel
end Exhaustive51
