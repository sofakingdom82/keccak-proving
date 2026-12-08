import Profile61Boxes16
import Profile61Rows0
import Profile61Rows1
import Profile61Rows11
import Profile61Rows12
import Profile61Rows13
import Profile61Rows14
import Profile61Rows15
import Profile61Rows16
import Profile61Rows20
import Profile61Rows21
import Profile61Rows22
import Profile61Rows24
import Profile61Rows26
import Profile61Rows28
import Profile61Rows29
import Profile61Rows30
import Profile61Rows36
import Profile61Rows38
import Profile61Rows7
import Profile61Rows9
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1530 : Tree := (.branch 0 2 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 3 (.branch 6 1 .skip (.bad r39)) (.bad r216))) (.bad r215))) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r216))) (.bad r38)) (.bad r215))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r216))) (.bad r38)) (.bad r215)))) (.bad r37))))
theorem valid1530 : node1530.valid ![1,2,1,0,2,0,0,0] ![5,2,1,0,2,4,3,2]=true := by decide +kernel
def node1531 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 6 1 .skip (.branch 7 1 (.branch 5 3 .skip (.bad r48)) (.bad r218))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.bad r54))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 6 .skip (.bad r61))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r222))) (.branch 5 1 (.branch 7 1 (.branch 4 7 .skip (.bad r63)) (.bad r56)) (.bad r221))) (.bad r57))) (.bad r220)) (.bad r219)))
theorem valid1531 : node1531.valid ![1,2,1,0,3,0,0,0] ![1,2,1,0,7,3,2,2]=true := by decide +kernel
def node1532 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r46))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r218))) (.bad r45))) (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r43))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r218))) (.bad r45))))
theorem valid1532 : node1532.valid ![2,2,1,0,3,0,0,0] ![5,2,1,0,3,3,2,2]=true := by decide +kernel
def node1533 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r54))) (.branch 6 2 (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.branch 5 1 .skip (.branch 4 7 (.branch 5 2 .skip (.bad r61)) (.bad r64)))) (.branch 4 6 (.branch 5 1 .skip (.bad r58)) (.bad r222))) (.branch 5 1 (.branch 7 1 (.branch 4 7 .skip (.bad r63)) (.bad r56)) (.bad r221))) (.bad r57))) (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r53))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r222))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r4525))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r221))) (.bad r57)) (.bad r4524)))) (.bad r220)) (.bad r219))
theorem valid1533 : node1533.valid ![2,2,1,0,4,0,0,0] ![5,2,1,0,7,3,2,2]=true := by decide +kernel
def node1534 : Tree := .branch 4 4 node1532 node1533
theorem valid1534 : node1534.valid ![2,2,1,0,3,0,0,0] ![5,2,1,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1532,valid1533⟩
def node1535 : Tree := .branch 0 2 node1531 node1534
theorem valid1535 : node1535.valid ![1,2,1,0,3,0,0,0] ![5,2,1,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1531,valid1534⟩
def node1536 : Tree := (.bad r49)
theorem valid1536 : node1536.valid ![1,2,1,0,3,4,0,0] ![5,2,1,0,7,4,2,2]=true := by decide +kernel
def node1537 : Tree := .branch 5 4 node1535 node1536
theorem valid1537 : node1537.valid ![1,2,1,0,3,0,0,0] ![5,2,1,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1535,valid1536⟩
def node1538 : Tree := (.bad r217)
theorem valid1538 : node1538.valid ![1,2,1,0,3,0,3,0] ![5,2,1,0,7,4,3,2]=true := by decide +kernel
def node1539 : Tree := .branch 6 3 node1537 node1538
theorem valid1539 : node1539.valid ![1,2,1,0,3,0,0,0] ![5,2,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1537,valid1538⟩
def node1540 : Tree := .branch 4 3 node1530 node1539
theorem valid1540 : node1540.valid ![1,2,1,0,2,0,0,0] ![5,2,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1530,valid1539⟩
def node1541 : Tree := .branch 0 1 node1529 node1540
theorem valid1541 : node1541.valid ![0,2,1,0,2,0,0,0] ![5,2,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1529,valid1540⟩
def node1542 : Tree := (.bad r41)
theorem valid1542 : node1542.valid ![0,2,1,0,2,5,0,0] ![5,2,1,0,7,5,3,2]=true := by decide +kernel
def node1543 : Tree := .branch 5 5 node1541 node1542
theorem valid1543 : node1543.valid ![0,2,1,0,2,0,0,0] ![5,2,1,0,7,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1541,valid1542⟩
def node1544 : Tree := (.bad r34)
theorem valid1544 : node1544.valid ![0,2,1,0,2,0,4,0] ![5,2,1,0,7,5,4,2]=true := by decide +kernel
def node1545 : Tree := .branch 6 4 node1543 node1544
theorem valid1545 : node1545.valid ![0,2,1,0,2,0,0,0] ![5,2,1,0,7,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1543,valid1544⟩
def node1546 : Tree := (.bad r214)
theorem valid1546 : node1546.valid ![0,2,1,0,2,0,0,3] ![5,2,1,0,7,5,4,3]=true := by decide +kernel
def node1547 : Tree := .branch 7 3 node1545 node1546
theorem valid1547 : node1547.valid ![0,2,1,0,2,0,0,0] ![5,2,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1545,valid1546⟩
def node1548 : Tree := .branch 4 2 node1528 node1547
theorem valid1548 : node1548.valid ![0,2,1,0,1,0,0,0] ![5,2,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1528,valid1547⟩
def node1549 : Tree := .branch 4 1 node1525 node1548
theorem valid1549 : node1549.valid ![0,2,1,0,0,0,0,0] ![5,2,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1525,valid1548⟩
def node1550 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 6 3 .skip (.bad r14)) (.bad r17))) (.bad r19))) (.bad r209))) (.bad r10))) (.bad r207)))
theorem valid1550 : node1550.valid ![0,3,1,0,0,0,0,0] ![0,3,1,0,0,5,4,3]=true := by decide +kernel
def node1551 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4)))) (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.branch 5 4 (.branch 7 1 .skip (.bad r13)) (.bad r17))) (.bad r19))) (.bad r209))) (.bad r10))) (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 0 4 .skip (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7)))) (.bad r8))) (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 3 (.branch 7 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r14)) (.bad r19))) (.bad r209))) (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r18))) (.bad r14)) (.bad r209)))) (.bad r10)))) (.bad r207)))
theorem valid1551 : node1551.valid ![1,3,1,0,0,0,0,0] ![5,3,1,0,0,5,4,3]=true := by decide +kernel
def node1552 : Tree := .branch 0 1 node1550 node1551
theorem valid1552 : node1552.valid ![0,3,1,0,0,0,0,0] ![5,3,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1550,valid1551⟩
def node1553 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r23))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r212))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r26))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30))) (.bad r27))) (.bad r25)) (.bad r24)))
theorem valid1553 : node1553.valid ![0,3,1,0,1,0,0,0] ![0,3,1,0,1,5,4,3]=true := by decide +kernel
def node1554 : Tree := (.branch 7 1 .skip (.branch 6 1 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r22)) (.bad r211))))
theorem valid1554 : node1554.valid ![1,3,1,0,1,0,0,0] ![5,3,1,0,1,0,4,3]=true := by decide +kernel
def node1555 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30))) (.bad r27)))
theorem valid1555 : node1555.valid ![1,3,1,0,1,1,0,0] ![1,3,1,0,1,5,3,2]=true := by decide +kernel
def node1556 : Tree := (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30))) (.branch 5 5 (.branch 0 4 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.branch 0 5 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r28)) (.bad r29)) (.bad r31))) (.bad r30))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r26)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r29))) (.branch 6 1 (.branch 7 1 .skip (.bad r31)) (.bad r213))) (.bad r28)) (.bad r30))))) (.bad r4612))) (.bad r27)))
theorem valid1556 : node1556.valid ![2,3,1,0,1,1,0,0] ![5,3,1,0,1,5,3,2]=true := by decide +kernel
def node1557 : Tree := .branch 0 2 node1555 node1556
theorem valid1557 : node1557.valid ![1,3,1,0,1,1,0,0] ![5,3,1,0,1,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1555,valid1556⟩
def node1558 : Tree := (.bad r25)
theorem valid1558 : node1558.valid ![1,3,1,0,1,1,4,0] ![5,3,1,0,1,5,4,2]=true := by decide +kernel
def node1559 : Tree := .branch 6 4 node1557 node1558
theorem valid1559 : node1559.valid ![1,3,1,0,1,1,0,0] ![5,3,1,0,1,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1557,valid1558⟩
def node1560 : Tree := (.bad r24)
theorem valid1560 : node1560.valid ![1,3,1,0,1,1,0,3] ![5,3,1,0,1,5,4,3]=true := by decide +kernel
def node1561 : Tree := .branch 7 3 node1559 node1560
theorem valid1561 : node1561.valid ![1,3,1,0,1,1,0,0] ![5,3,1,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1559,valid1560⟩
def node1562 : Tree := .branch 5 1 node1554 node1561
theorem valid1562 : node1562.valid ![1,3,1,0,1,0,0,0] ![5,3,1,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1554,valid1561⟩
def node1563 : Tree := .branch 0 1 node1553 node1562
theorem valid1563 : node1563.valid ![0,3,1,0,1,0,0,0] ![5,3,1,0,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1553,valid1562⟩
def node1564 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r33))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r216))) (.bad r38)) (.bad r215))) (.bad r37))) (.branch 6 3 (.branch 5 4 (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r46))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r218))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r54))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 6 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r222)) (.bad r1068))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r221))) (.bad r57)) (.bad r1067))) (.bad r220)) (.bad r219))) (.bad r49)) (.bad r217)))
theorem valid1564 : node1564.valid ![0,3,1,0,2,0,0,0] ![0,3,1,0,7,4,3,2]=true := by decide +kernel
def node1565 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r23))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r36))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r216))) (.bad r38)) (.bad r215))) (.bad r37))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r23)) (.bad r33)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r35))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r40))) (.bad r216))) (.bad r38)) (.bad r215))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r35)) (.bad r36)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r216))) (.branch 5 3 (.branch 7 1 .skip (.bad r39)) (.bad r4613))) (.bad r38)) (.bad r215)))) (.bad r37))))
theorem valid1565 : node1565.valid ![1,3,1,0,2,0,0,0] ![5,3,1,0,2,4,3,2]=true := by decide +kernel
def node1566 : Tree := (.branch 4 4 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r218))) (.bad r45))) (.branch 7 2 (.branch 5 3 (.branch 4 5 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r52))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r53))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1068))) (.branch 6 1 (.branch 7 1 (.branch 4 7 .skip (.bad r64)) (.bad r58)) (.bad r221))) (.bad r57)) (.bad r1067))) (.bad r220)) (.bad r219)))
theorem valid1566 : node1566.valid ![1,3,1,0,3,0,0,0] ![1,3,1,0,7,3,2,2]=true := by decide +kernel
def node1567 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r44))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r46)) (.bad r48)))) (.branch 6 1 (.branch 5 3 .skip (.bad r47)) (.bad r218))) (.bad r45))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r47))) (.branch 7 1 (.branch 5 3 .skip (.bad r48)) (.bad r218))) (.bad r45)) (.bad r4614))))
theorem valid1567 : node1567.valid ![2,3,1,0,3,0,0,0] ![5,3,1,0,3,3,2,2]=true := by decide +kernel
def node1568 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r51))) (.bad r53))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 7 .skip (.branch 7 1 .skip (.bad r62))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1068))) (.branch 4 6 (.branch 7 1 .skip (.bad r58)) (.bad r3787))) (.bad r57)) (.bad r1067))) (.branch 4 5 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r52)) (.bad r54)))) (.branch 6 1 (.branch 5 2 .skip (.bad r53)) (.bad r4616))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 6 .skip (.bad r222))) (.branch 4 6 (.branch 7 1 .skip (.bad r56)) (.bad r1068))) (.branch 4 6 (.branch 6 1 (.branch 7 1 .skip (.bad r58)) (.bad r221)) (.bad r3787))) (.bad r57)) (.bad r1067)))) (.bad r220)) (.bad r219))
theorem valid1568 : node1568.valid ![2,3,1,0,4,0,0,0] ![5,3,1,0,7,3,2,2]=true := by decide +kernel
def node1569 : Tree := .branch 4 4 node1567 node1568
theorem valid1569 : node1569.valid ![2,3,1,0,3,0,0,0] ![5,3,1,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1567,valid1568⟩
def node1570 : Tree := .branch 0 2 node1566 node1569
theorem valid1570 : node1570.valid ![1,3,1,0,3,0,0,0] ![5,3,1,0,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1566,valid1569⟩
def node1571 : Tree := (.bad r49)
theorem valid1571 : node1571.valid ![1,3,1,0,3,4,0,0] ![5,3,1,0,7,4,2,2]=true := by decide +kernel
def node1572 : Tree := .branch 5 4 node1570 node1571
theorem valid1572 : node1572.valid ![1,3,1,0,3,0,0,0] ![5,3,1,0,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1570,valid1571⟩
def node1573 : Tree := (.bad r217)
theorem valid1573 : node1573.valid ![1,3,1,0,3,0,3,0] ![5,3,1,0,7,4,3,2]=true := by decide +kernel
def node1574 : Tree := .branch 6 3 node1572 node1573
theorem valid1574 : node1574.valid ![1,3,1,0,3,0,0,0] ![5,3,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1572,valid1573⟩
def node1575 : Tree := .branch 4 3 node1565 node1574
theorem valid1575 : node1575.valid ![1,3,1,0,2,0,0,0] ![5,3,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1565,valid1574⟩
def node1576 : Tree := .branch 0 1 node1564 node1575
theorem valid1576 : node1576.valid ![0,3,1,0,2,0,0,0] ![5,3,1,0,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1564,valid1575⟩
def node1577 : Tree := (.bad r41)
theorem valid1577 : node1577.valid ![0,3,1,0,2,5,0,0] ![5,3,1,0,7,5,3,2]=true := by decide +kernel
def node1578 : Tree := .branch 5 5 node1576 node1577
theorem valid1578 : node1578.valid ![0,3,1,0,2,0,0,0] ![5,3,1,0,7,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1576,valid1577⟩
def node1579 : Tree := (.bad r34)
theorem valid1579 : node1579.valid ![0,3,1,0,2,0,4,0] ![5,3,1,0,7,5,4,2]=true := by decide +kernel
def node1580 : Tree := .branch 6 4 node1578 node1579
theorem valid1580 : node1580.valid ![0,3,1,0,2,0,0,0] ![5,3,1,0,7,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1578,valid1579⟩
def node1581 : Tree := (.bad r214)
theorem valid1581 : node1581.valid ![0,3,1,0,2,0,0,3] ![5,3,1,0,7,5,4,3]=true := by decide +kernel
def node1582 : Tree := .branch 7 3 node1580 node1581
theorem valid1582 : node1582.valid ![0,3,1,0,2,0,0,0] ![5,3,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1580,valid1581⟩
def node1583 : Tree := .branch 4 2 node1563 node1582
theorem valid1583 : node1583.valid ![0,3,1,0,1,0,0,0] ![5,3,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1563,valid1582⟩
def node1584 : Tree := .branch 4 1 node1552 node1583
theorem valid1584 : node1584.valid ![0,3,1,0,0,0,0,0] ![5,3,1,0,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1552,valid1583⟩
def node1585 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 .skip (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 5 (.branch 6 3 (.branch 7 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r14)) (.bad r19))) (.bad r209))) (.bad r10))) (.bad r207)))
theorem valid1585 : node1585.valid ![0,4,1,0,0,0,0,0] ![0,4,1,0,0,5,4,3]=true := by decide +kernel
def node1586 : Tree := (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4))))
theorem valid1586 : node1586.valid ![1,4,1,0,0,0,0,0] ![5,4,1,0,0,0,4,3]=true := by decide +kernel
def node1587 : Tree := (.branch 0 2 (.branch 5 2 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r8))) (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 4 .skip (.bad r17))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r18))) (.bad r14)) (.bad r209))) (.bad r10))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 5 5 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r13)) (.bad r16))) (.bad r18))) (.bad r14)) (.bad r209))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r4702))) (.bad r209))) (.bad r4701))) (.bad r10))))
theorem valid1587 : node1587.valid ![1,4,1,0,0,1,0,0] ![5,4,1,0,0,5,3,3]=true := by decide +kernel
def node1588 : Tree := (.bad r207)
theorem valid1588 : node1588.valid ![1,4,1,0,0,1,4,0] ![5,4,1,0,0,5,4,3]=true := by decide +kernel
def node1589 : Tree := .branch 6 4 node1587 node1588
theorem valid1589 : node1589.valid ![1,4,1,0,0,1,0,0] ![5,4,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1587,valid1588⟩
def node1590 : Tree := .branch 5 1 node1586 node1589
theorem valid1590 : node1590.valid ![1,4,1,0,0,0,0,0] ![5,4,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1586,valid1589⟩
def node1591 : Tree := .branch 0 1 node1585 node1590
theorem valid1591 : node1591.valid ![0,4,1,0,0,0,0,0] ![5,4,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1585,valid1590⟩
def node1592 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3)))) (.branch 6 4 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r1494))) (.bad r209))) (.bad r10)) (.bad r1493))) (.bad r207)))
theorem valid1592 : node1592.valid ![0,5,1,0,0,0,0,0] ![0,5,1,0,0,5,4,3]=true := by decide +kernel
def node1593 : Tree := (.branch 6 1 .skip (.branch 7 3 (.branch 6 2 .skip (.branch 1 7 (.branch 6 3 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.bad r3)) (.bad r4)))) (.branch 7 2 (.branch 6 3 .skip (.branch 1 8 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.branch 6 4 (.branch 7 1 .skip (.branch 1 9 .skip (.bad r2272))) (.bad r2101)))) (.bad r1915)))) (.bad r1696)))
theorem valid1593 : node1593.valid ![0,6,1,0,0,0,0,0] ![0,10,1,0,0,0,4,3]=true := by decide +kernel
def node1594 : Tree := (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r1698))) (.bad r209)) (.bad r1697))) (.bad r10)) (.bad r1493)))
theorem valid1594 : node1594.valid ![0,6,1,0,0,1,0,0] ![0,6,1,0,0,5,3,3]=true := by decide +kernel
def node1595 : Tree := (.branch 7 3 (.branch 5 5 (.branch 1 8 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r1494)) (.bad r1698))) (.bad r1697))) (.bad r1493))) (.branch 5 2 (.branch 6 1 .skip (.branch 1 9 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r2102))) (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r2493))) (.bad r2102))) (.bad r2273)))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1697)) (.bad r2056)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 (.branch 1 10 .skip (.bad r2494)) (.bad r208)) (.bad r1494))) (.bad r1698))) (.bad r1493)) (.bad r2103)))) (.bad r1917)) (.bad r1916))
theorem valid1595 : node1595.valid ![0,7,1,0,0,1,0,0] ![0,10,1,0,0,5,3,3]=true := by decide +kernel
def node1596 : Tree := .branch 1 7 node1594 node1595
theorem valid1596 : node1596.valid ![0,6,1,0,0,1,0,0] ![0,10,1,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1594,valid1595⟩
def node1597 : Tree := (.bad r207)
theorem valid1597 : node1597.valid ![0,6,1,0,0,1,4,0] ![0,10,1,0,0,5,4,3]=true := by decide +kernel
def node1598 : Tree := .branch 6 4 node1596 node1597
theorem valid1598 : node1598.valid ![0,6,1,0,0,1,0,0] ![0,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1596,valid1597⟩
def node1599 : Tree := .branch 5 1 node1593 node1598
theorem valid1599 : node1599.valid ![0,6,1,0,0,0,0,0] ![0,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1593,valid1598⟩
def node1600 : Tree := .branch 1 6 node1592 node1599
theorem valid1600 : node1600.valid ![0,5,1,0,0,0,0,0] ![0,10,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1592,valid1599⟩
def node1601 : Tree := (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.branch 6 3 (.branch 7 3 .skip (.bad r2)) (.bad r3))) (.bad r4))))
theorem valid1601 : node1601.valid ![1,5,1,0,0,0,0,0] ![5,5,1,0,0,0,4,3]=true := by decide +kernel
def node1602 : Tree := (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r7))) (.bad r8))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r208))) (.branch 7 2 (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.branch 5 5 (.branch 6 2 .skip (.bad r17)) (.bad r19)))) (.branch 6 1 (.branch 5 5 .skip (.bad r18)) (.bad r1494))) (.bad r209))) (.bad r10)) (.bad r1493))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r4025))) (.bad r209)) (.bad r4024))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r4025))) (.branch 7 1 (.branch 5 5 .skip (.bad r19)) (.bad r1494))) (.bad r209)) (.bad r4024)))) (.bad r10)) (.bad r1493)))) (.bad r207))
theorem valid1602 : node1602.valid ![1,5,1,0,0,1,0,0] ![5,5,1,0,0,5,4,3]=true := by decide +kernel
def node1603 : Tree := .branch 5 1 node1601 node1602
theorem valid1603 : node1603.valid ![1,5,1,0,0,0,0,0] ![5,5,1,0,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1601,valid1602⟩
def node1604 : Tree := (.branch 0 2 (.branch 6 1 .skip (.branch 7 3 (.branch 6 2 .skip (.branch 1 7 (.branch 6 3 .skip (.branch 7 1 .skip (.branch 6 4 (.branch 7 2 .skip (.bad r3)) (.bad r4)))) (.branch 7 2 (.branch 6 3 .skip (.branch 7 1 (.branch 1 9 .skip (.branch 6 4 .skip (.bad r2101))) (.bad r3201))) (.bad r1915)))) (.bad r1696))) (.branch 1 10 (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 7 3 (.branch 6 2 .skip (.branch 7 2 (.branch 6 3 .skip (.branch 0 3 (.branch 1 7 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.branch 7 1 (.branch 1 9 .skip (.branch 6 4 .skip (.bad r2101))) (.bad r3201))) (.branch 1 9 (.branch 6 4 (.branch 7 1 .skip (.branch 1 7 .skip (.bad r3201))) (.branch 7 1 (.branch 0 5 (.branch 1 8 .skip (.bad r2101)) (.bad r7076)) (.bad r4))) .skip))) (.bad r4093))) (.bad r1696))) .skip))
theorem valid1604 : node1604.valid ![1,6,1,0,0,0,0,0] ![5,10,1,0,0,0,4,3]=true := by decide +kernel
def node1605 : Tree := (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r7)) (.bad r8))) (.bad r9)))) (.branch 6 3 (.branch 7 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r1698)) (.bad r3077))) (.bad r209)) (.bad r1697))) (.bad r10)) (.bad r1493)))
theorem valid1605 : node1605.valid ![1,6,1,0,0,1,0,0] ![1,6,1,0,0,5,3,3]=true := by decide +kernel
def node1606 : Tree := (.branch 7 3 (.branch 5 5 (.branch 1 8 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 4 (.branch 6 1 (.branch 7 2 .skip (.bad r209)) (.bad r1494)) (.bad r1698))) (.bad r1697))) (.bad r1493))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 7 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r2493))) (.bad r2102))) (.bad r3202))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 1 10 .skip (.bad r2495)) (.bad r1697))) (.bad r2056))) (.branch 5 4 (.branch 6 2 (.branch 5 3 (.branch 1 10 .skip (.branch 6 1 .skip (.bad r2494))) (.branch 6 1 (.branch 1 10 .skip (.bad r2496)) (.bad r1494))) (.bad r208)) (.bad r1698))) (.bad r1493)) (.bad r2103)))) (.bad r1917)) (.bad r1916))
theorem valid1606 : node1606.valid ![1,7,1,0,0,1,0,0] ![1,10,1,0,0,5,3,3]=true := by decide +kernel
def node1607 : Tree := .branch 1 7 node1605 node1606
theorem valid1607 : node1607.valid ![1,6,1,0,0,1,0,0] ![1,10,1,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1605,valid1606⟩
def node1608 : Tree := (.branch 6 1 .skip (.branch 0 3 (.branch 1 7 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 7 2 (.branch 6 2 .skip (.branch 6 3 (.branch 1 9 .skip (.branch 7 1 .skip (.bad r2102))) (.branch 7 1 (.branch 1 9 .skip (.bad r3414)) (.bad r9)))) (.bad r3202))) (.branch 1 9 (.branch 0 4 (.branch 7 1 .skip (.branch 6 3 (.branch 6 2 (.branch 1 8 .skip (.branch 7 2 .skip (.bad r3202))) (.branch 7 2 (.branch 1 8 .skip (.bad r2102)) (.bad r8))) (.bad r9))) (.branch 1 8 (.branch 7 1 .skip (.branch 7 2 (.branch 6 2 .skip (.branch 0 5 (.branch 6 3 .skip (.bad r9)) (.bad r7077))) (.bad r6021))) .skip)) .skip)))
theorem valid1608 : node1608.valid ![2,6,1,0,0,1,0,0] ![5,9,1,0,0,1,3,2]=true := by decide +kernel
def node1609 : Tree := (.branch 1 7 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 5 .skip (.branch 7 1 .skip (.bad r18))) (.branch 5 4 (.branch 7 1 .skip (.bad r1494)) (.bad r3077))) (.bad r209)) (.bad r1697))) (.branch 5 5 (.branch 1 8 (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r208)))) (.branch 6 2 (.branch 7 2 (.branch 5 4 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r1494))) (.branch 6 1 (.branch 7 1 .skip (.bad r1698)) (.bad r3077))) (.bad r209)) (.bad r1697))) (.branch 7 2 (.branch 1 9 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r1697)) (.bad r2056)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r208)) (.bad r1494))) (.bad r1698))) (.branch 6 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r1698))) (.branch 7 1 (.branch 5 4 .skip (.bad r2056)) (.bad r3415))) (.bad r4303))) (.bad r2103))) (.bad r1917)))
theorem valid1609 : node1609.valid ![2,6,1,0,0,2,0,0] ![2,9,1,0,0,5,2,2]=true := by decide +kernel
def node1610 : Tree := (.branch 1 9 (.branch 5 3 (.branch 0 4 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 6 1 (.branch 1 8 .skip (.bad r2103)) (.bad r11))) (.bad r208))) (.branch 1 8 (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.branch 0 5 (.branch 6 1 .skip (.bad r11)) (.bad r7078))) (.bad r208))) .skip)) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 5 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r1917)) (.bad r6022))) (.branch 5 4 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1698))) (.branch 5 4 (.branch 7 1 .skip (.bad r1494)) (.bad r3077))) (.bad r209)) (.bad r1697))) .skip)
theorem valid1610 : node1610.valid ![3,6,1,0,0,2,0,0] ![5,9,1,0,0,5,2,2]=true := by decide +kernel
def node1611 : Tree := .branch 0 3 node1609 node1610
theorem valid1611 : node1611.valid ![2,6,1,0,0,2,0,0] ![5,9,1,0,0,5,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1609,valid1610⟩
def node1612 : Tree := (.bad r1493)
theorem valid1612 : node1612.valid ![2,6,1,0,0,2,3,0] ![5,9,1,0,0,5,3,2]=true := by decide +kernel
def node1613 : Tree := .branch 6 3 node1611 node1612
theorem valid1613 : node1613.valid ![2,6,1,0,0,2,0,0] ![5,9,1,0,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1611,valid1612⟩
def node1614 : Tree := .branch 5 2 node1608 node1613
theorem valid1614 : node1614.valid ![2,6,1,0,0,1,0,0] ![5,9,1,0,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1608,valid1613⟩
def node1615 : Tree := .skip
theorem valid1615 : node1615.valid ![2,10,1,0,0,1,0,0] ![5,10,1,0,0,5,3,2]=true := by decide +kernel
def node1616 : Tree := .branch 1 10 node1614 node1615
theorem valid1616 : node1616.valid ![2,6,1,0,0,1,0,0] ![5,10,1,0,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1614,valid1615⟩
def node1617 : Tree := (.bad r4094)
theorem valid1617 : node1617.valid ![2,6,1,0,0,1,0,3] ![5,10,1,0,0,5,3,3]=true := by decide +kernel
def node1618 : Tree := .branch 7 3 node1616 node1617
theorem valid1618 : node1618.valid ![2,6,1,0,0,1,0,0] ![5,10,1,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1616,valid1617⟩
def node1619 : Tree := .branch 0 2 node1607 node1618
theorem valid1619 : node1619.valid ![1,6,1,0,0,1,0,0] ![5,10,1,0,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1607,valid1618⟩

end
end Profile61
