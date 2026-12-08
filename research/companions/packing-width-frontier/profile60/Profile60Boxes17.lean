import Profile60Boxes16
import Profile60Rows0
import Profile60Rows1
import Profile60Rows10
import Profile60Rows11
import Profile60Rows12
import Profile60Rows13
import Profile60Rows14
import Profile60Rows15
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
def node1530 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r25)) (.bad r26)))) (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r103))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r143))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r495))) (.bad r178))) (.bad r104)) (.bad r494))) (.bad r176)))
theorem valid1530 : node1530.valid ![0,2,3,1,0,0,0] ![0,2,3,1,5,4,3]=true := by decide +kernel
def node1531 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 3 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r26)) (.bad r102))) (.bad r175))))
theorem valid1531 : node1531.valid ![1,2,3,1,0,0,0] ![5,2,3,1,0,4,3]=true := by decide +kernel
def node1532 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r28))) (.bad r103))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r143)) (.bad r179)))) (.branch 5 1 (.branch 4 5 .skip (.bad r144)) (.bad r495))) (.bad r178))) (.bad r104)) (.bad r494))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r28)) (.bad r103))) (.bad r141)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r142))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r179))) (.bad r2117))) (.bad r178)) (.bad r2116))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r142)) (.bad r177)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r2117))) (.branch 6 1 (.branch 4 5 .skip (.bad r179)) (.bad r495))) (.bad r178)) (.bad r2116)))) (.bad r104)) (.bad r494)))) (.bad r176))
theorem valid1532 : node1532.valid ![1,2,3,1,1,0,0] ![5,2,3,1,5,4,3]=true := by decide +kernel
def node1533 : Tree := .branch 4 1 node1531 node1532
theorem valid1533 : node1533.valid ![1,2,3,1,0,0,0] ![5,2,3,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1531,valid1532⟩
def node1534 : Tree := .branch 0 1 node1530 node1533
theorem valid1534 : node1534.valid ![0,2,3,1,0,0,0] ![5,2,3,1,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1530,valid1533⟩
def node1535 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r145))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r497))) (.branch 6 2 (.branch 5 1 .skip (.branch 4 4 (.branch 5 3 (.branch 6 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r148))) (.bad r147)) (.bad r378))) (.bad r498))) (.bad r146)))
theorem valid1535 : node1535.valid ![0,2,3,2,0,0,0] ![0,2,3,2,4,3,3]=true := by decide +kernel
def node1536 : Tree := (.branch 0 2 (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r108))) (.bad r145))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r497))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r182))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r110)) (.bad r148))) (.bad r183))) (.bad r147)) (.bad r498))) (.bad r146))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r108)) (.bad r145))) (.bad r180)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r497))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r182)) (.bad r378)))) (.branch 5 1 (.branch 4 4 .skip (.bad r183)) (.bad r2119))) (.bad r498))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r497)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r182)) (.bad r378)))) (.branch 5 1 (.branch 4 4 .skip (.bad r183)) (.bad r2119))) (.bad r498)))) (.bad r146)) (.bad r2118))))
theorem valid1536 : node1536.valid ![1,2,3,2,0,0,0] ![5,2,3,2,4,3,3]=true := by decide +kernel
def node1537 : Tree := .branch 0 1 node1535 node1536
theorem valid1537 : node1537.valid ![0,2,3,2,0,0,0] ![5,2,3,2,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1535,valid1536⟩
def node1538 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r380)) (.bad r501))) (.bad r152)) (.bad r379))) (.bad r185))) (.branch 5 3 (.branch 4 4 (.branch 3 5 (.branch 4 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r154))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r190))) (.bad r503))) (.bad r189)) (.bad r502))) (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r192)) (.bad r194)))) (.branch 5 1 (.branch 4 2 .skip (.bad r193)) (.bad r504))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.branch 4 1 .skip (.bad r505))) (.branch 3 7 (.branch 4 1 .skip (.bad r197)) (.bad r386))) (.branch 4 1 (.branch 6 1 (.branch 3 8 .skip (.bad r199)) (.bad r195)) (.bad r385))) (.bad r196))) (.bad r384)) (.bad r383))) (.bad r191)) (.bad r381)))
theorem valid1538 : node1538.valid ![0,2,3,3,0,0,0] ![0,2,3,8,4,3,2]=true := by decide +kernel
def node1539 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r51)) (.bad r113)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r114)) (.bad r151)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r152)) (.bad r186)) (.bad r380))) (.bad r379))) (.bad r185))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2120))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r379))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r186))) (.bad r380))) (.bad r185)) (.bad r2121))) (.branch 4 1 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r500))) (.bad r2120))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r379)) (.bad r501)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r151)) (.bad r186)) (.bad r3023))) (.bad r380))) (.bad r185)) (.bad r2121)))))
theorem valid1539 : node1539.valid ![1,2,3,3,0,0,0] ![5,2,3,3,3,3,2]=true := by decide +kernel
def node1540 : Tree := (.branch 3 5 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r503)) (.bad r1522))) (.bad r189)) (.bad r502))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 6 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r194))) (.bad r1524))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r386))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r1488))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r197)) (.bad r385)) (.bad r505))) (.bad r1487))) (.bad r384)) (.bad r383)) (.bad r1523)))
theorem valid1540 : node1540.valid ![1,2,3,4,0,0,0] ![1,2,3,8,3,2,2]=true := by decide +kernel
def node1541 : Tree := (.branch 0 3 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r156))) (.branch 4 2 (.branch 6 1 .skip (.bad r382)) (.bad r1522))) (.bad r189)) (.bad r502))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r154)) (.bad r188)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 3 .skip (.bad r3025))) (.bad r503))) (.branch 4 2 (.branch 6 1 .skip (.bad r382)) (.bad r1522))) (.bad r189)) (.bad r502))))
theorem valid1541 : node1541.valid ![2,2,3,4,0,0,0] ![5,2,3,4,3,2,2]=true := by decide +kernel
def node1542 : Tree := (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 0 3 (.branch 3 6 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r194))) (.bad r1524))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 7 .skip (.bad r386))) (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r1488))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r197)) (.bad r385)) (.bad r505))) (.bad r1487))) (.branch 3 6 (.branch 5 1 (.branch 6 1 .skip (.branch 4 1 .skip (.bad r1524))) (.branch 6 1 (.branch 4 1 .skip (.branch 0 4 (.branch 4 2 .skip (.bad r194)) (.bad r3026))) (.bad r504))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 8 .skip (.branch 0 4 .skip (.bad r2962))) (.branch 0 4 (.branch 3 7 .skip (.bad r386)) (.bad r3028))) (.branch 0 4 (.branch 3 7 (.branch 6 1 .skip (.bad r195)) (.bad r1488)) (.bad r3029))) (.branch 3 7 (.branch 5 1 (.branch 6 1 .skip (.bad r197)) (.bad r385)) (.bad r505))) (.bad r1487)))) (.bad r384)) (.bad r383)) (.bad r1523))
theorem valid1542 : node1542.valid ![2,2,3,5,0,0,0] ![5,2,3,8,3,2,2]=true := by decide +kernel
def node1543 : Tree := .branch 3 5 node1541 node1542
theorem valid1543 : node1543.valid ![2,2,3,4,0,0,0] ![5,2,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1541,valid1542⟩
def node1544 : Tree := .branch 0 2 node1540 node1543
theorem valid1544 : node1544.valid ![1,2,3,4,0,0,0] ![5,2,3,8,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1540,valid1543⟩
def node1545 : Tree := (.bad r381)
theorem valid1545 : node1545.valid ![1,2,3,4,0,3,0] ![5,2,3,8,3,3,2]=true := by decide +kernel
def node1546 : Tree := .branch 5 3 node1544 node1545
theorem valid1546 : node1546.valid ![1,2,3,4,0,0,0] ![5,2,3,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1544,valid1545⟩
def node1547 : Tree := .branch 3 4 node1539 node1546
theorem valid1547 : node1547.valid ![1,2,3,3,0,0,0] ![5,2,3,8,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1539,valid1546⟩
def node1548 : Tree := (.bad r1521)
theorem valid1548 : node1548.valid ![1,2,3,3,4,0,0] ![5,2,3,8,4,3,2]=true := by decide +kernel
def node1549 : Tree := .branch 4 4 node1547 node1548
theorem valid1549 : node1549.valid ![1,2,3,3,0,0,0] ![5,2,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1547,valid1548⟩
def node1550 : Tree := .branch 0 1 node1538 node1549
theorem valid1550 : node1550.valid ![0,2,3,3,0,0,0] ![5,2,3,8,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1538,valid1549⟩
def node1551 : Tree := (.bad r184)
theorem valid1551 : node1551.valid ![0,2,3,3,0,0,3] ![5,2,3,8,4,3,3]=true := by decide +kernel
def node1552 : Tree := .branch 6 3 node1550 node1551
theorem valid1552 : node1552.valid ![0,2,3,3,0,0,0] ![5,2,3,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1550,valid1551⟩
def node1553 : Tree := .branch 3 3 node1537 node1552
theorem valid1553 : node1553.valid ![0,2,3,2,0,0,0] ![5,2,3,8,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1537,valid1552⟩
def node1554 : Tree := (.bad r499)
theorem valid1554 : node1554.valid ![0,2,3,2,5,0,0] ![5,2,3,8,5,3,3]=true := by decide +kernel
def node1555 : Tree := .branch 4 5 node1553 node1554
theorem valid1555 : node1555.valid ![0,2,3,2,0,0,0] ![5,2,3,8,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1553,valid1554⟩
def node1556 : Tree := (.bad r496)
theorem valid1556 : node1556.valid ![0,2,3,2,0,4,0] ![5,2,3,8,5,4,3]=true := by decide +kernel
def node1557 : Tree := .branch 5 4 node1555 node1556
theorem valid1557 : node1557.valid ![0,2,3,2,0,0,0] ![5,2,3,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1555,valid1556⟩
def node1558 : Tree := .branch 3 2 node1534 node1557
theorem valid1558 : node1558.valid ![0,2,3,1,0,0,0] ![5,2,3,8,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1534,valid1557⟩
def node1559 : Tree := (.bad r377)
theorem valid1559 : node1559.valid ![0,2,3,1,6,0,0] ![5,2,3,8,6,4,3]=true := by decide +kernel
def node1560 : Tree := .branch 4 6 node1558 node1559
theorem valid1560 : node1560.valid ![0,2,3,1,0,0,0] ![5,2,3,8,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1558,valid1559⟩
def node1561 : Tree := (.bad r140)
theorem valid1561 : node1561.valid ![0,2,3,1,0,5,0] ![5,2,3,8,6,5,3]=true := by decide +kernel
def node1562 : Tree := .branch 5 5 node1560 node1561
theorem valid1562 : node1562.valid ![0,2,3,1,0,0,0] ![5,2,3,8,6,5,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1560,valid1561⟩
def node1563 : Tree := (.bad r139)
theorem valid1563 : node1563.valid ![0,2,3,1,0,0,4] ![5,2,3,8,6,5,4]=true := by decide +kernel
def node1564 : Tree := .branch 6 4 node1562 node1563
theorem valid1564 : node1564.valid ![0,2,3,1,0,0,0] ![5,2,3,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1562,valid1563⟩
def node1565 : Tree := .branch 3 1 node1529 node1564
theorem valid1565 : node1565.valid ![0,2,3,0,0,0,0] ![5,2,3,8,6,5,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1529,valid1564⟩
def node1566 : Tree := (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 5 2 (.branch 6 4 .skip (.bad r1)) (.bad r95))) (.bad r133))) (.bad r169))))
theorem valid1566 : node1566.valid ![0,3,3,0,0,0,0] ![5,3,3,0,0,4,4]=true := by decide +kernel
def node1567 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 2 (.branch 4 5 .skip (.branch 5 1 (.branch 6 1 .skip (.bad r493)) (.bad r615))) (.bad r137)) (.bad r492))) (.bad r172))) (.bad r135)) (.bad r171)))
theorem valid1567 : node1567.valid ![0,3,3,0,1,0,0] ![0,3,3,0,6,4,3]=true := by decide +kernel
def node1568 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r8))) (.bad r170))) (.branch 6 3 (.branch 5 4 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r11)) (.bad r98)))) (.branch 5 3 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r99)) (.bad r136)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 5 (.branch 5 1 (.branch 6 2 .skip (.bad r137)) (.bad r173)) (.bad r493))) (.bad r492))) (.bad r172))) (.bad r135)) (.bad r171)))
theorem valid1568 : node1568.valid ![1,3,3,0,1,0,0] ![1,3,3,0,5,4,3]=true := by decide +kernel
def node1569 : Tree := (.branch 5 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r613)))) (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r2172))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 4 .skip (.bad r492))) (.branch 4 5 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r173))) (.bad r493))) (.bad r172)) (.bad r2173))) (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r614))) (.bad r2172))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r492)) (.bad r615)))) (.branch 4 5 (.branch 5 1 .skip (.branch 0 4 (.branch 4 4 (.branch 5 2 .skip (.bad r136)) (.bad r173)) (.bad r3118))) (.bad r493))) (.bad r172)) (.bad r2173)))) (.bad r171))) (.bad r2171))
theorem valid1569 : node1569.valid ![2,3,3,0,1,0,0] ![5,3,3,0,5,4,3]=true := by decide +kernel
def node1570 : Tree := .branch 0 2 node1568 node1569
theorem valid1570 : node1570.valid ![1,3,3,0,1,0,0] ![5,3,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1568,valid1569⟩
def node1571 : Tree := (.bad r1562)
theorem valid1571 : node1571.valid ![1,3,3,0,6,0,0] ![5,3,3,0,6,4,3]=true := by decide +kernel
def node1572 : Tree := .branch 4 6 node1570 node1571
theorem valid1572 : node1572.valid ![1,3,3,0,1,0,0] ![5,3,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1570,valid1571⟩
def node1573 : Tree := .branch 0 1 node1567 node1572
theorem valid1573 : node1573.valid ![0,3,3,0,1,0,0] ![5,3,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1567,valid1572⟩
def node1574 : Tree := (.bad r96)
theorem valid1574 : node1574.valid ![0,3,3,0,1,0,4] ![5,3,3,0,6,4,4]=true := by decide +kernel
def node1575 : Tree := .branch 6 4 node1573 node1574
theorem valid1575 : node1575.valid ![0,3,3,0,1,0,0] ![5,3,3,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1573,valid1574⟩
def node1576 : Tree := .branch 4 1 node1566 node1575
theorem valid1576 : node1576.valid ![0,3,3,0,0,0,0] ![5,3,3,0,6,4,4]=true := Bool.and_eq_true_iff.mpr ⟨valid1566,valid1575⟩
def node1577 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.branch 0 3 (.branch 5 2 .skip (.bad r95)) (.bad r2238))) (.bad r133))) (.bad r169))))
theorem valid1577 : node1577.valid ![0,4,3,0,0,0,0] ![5,4,3,0,0,4,3]=true := by decide +kernel
def node1578 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r134))) (.bad r170))) (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r735))) (.branch 6 2 (.branch 5 3 (.branch 4 4 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r136))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 5 .skip (.bad r493))) (.branch 4 5 (.branch 6 1 .skip (.bad r173)) (.bad r615))) (.bad r492))) (.bad r172)) (.bad r736))) (.bad r171)))
theorem valid1578 : node1578.valid ![0,4,3,0,1,0,0] ![0,4,3,0,6,3,3]=true := by decide +kernel
def node1579 : Tree := (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r134))) (.bad r170))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r735))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r492)) (.bad r615)))) (.branch 5 1 (.branch 4 5 .skip (.bad r493)) (.bad r1614))) (.bad r736))) (.bad r171)) (.bad r1613)))
theorem valid1579 : node1579.valid ![1,4,3,0,1,0,0] ![1,4,3,0,5,3,3]=true := by decide +kernel
def node1580 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r613)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r614))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r492)) (.bad r615)))) (.branch 5 1 (.branch 4 5 .skip (.bad r493)) (.bad r1614))) (.bad r736))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r492)) (.bad r3245))) (.bad r615))) (.branch 5 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r493)) (.bad r3246))) (.bad r1614))) (.bad r736)))) (.bad r171)) (.bad r1613)))
theorem valid1580 : node1580.valid ![2,4,3,0,1,0,0] ![5,4,3,0,5,3,3]=true := by decide +kernel
def node1581 : Tree := .branch 0 2 node1579 node1580
theorem valid1581 : node1581.valid ![1,4,3,0,1,0,0] ![5,4,3,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1579,valid1580⟩
def node1582 : Tree := (.bad r1562)
theorem valid1582 : node1582.valid ![1,4,3,0,6,0,0] ![5,4,3,0,6,3,3]=true := by decide +kernel
def node1583 : Tree := .branch 4 6 node1581 node1582
theorem valid1583 : node1583.valid ![1,4,3,0,1,0,0] ![5,4,3,0,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1581,valid1582⟩
def node1584 : Tree := .branch 0 1 node1578 node1583
theorem valid1584 : node1584.valid ![0,4,3,0,1,0,0] ![5,4,3,0,6,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1578,valid1583⟩
def node1585 : Tree := (.bad r734)
theorem valid1585 : node1585.valid ![0,4,3,0,1,4,0] ![5,4,3,0,6,4,3]=true := by decide +kernel
def node1586 : Tree := .branch 5 4 node1584 node1585
theorem valid1586 : node1586.valid ![0,4,3,0,1,0,0] ![5,4,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1584,valid1585⟩
def node1587 : Tree := .branch 4 1 node1577 node1586
theorem valid1587 : node1587.valid ![0,4,3,0,0,0,0] ![5,4,3,0,6,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1577,valid1586⟩
def node1588 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))) (.bad r169)))) (.branch 5 4 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r613)))) (.branch 6 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r614))) (.bad r735))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r615))) (.bad r849))) (.bad r736)) (.bad r848))) (.bad r171))) (.bad r734)))
theorem valid1588 : node1588.valid ![0,5,3,0,0,0,0] ![0,5,3,0,5,4,3]=true := by decide +kernel
def node1589 : Tree := (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r956)))) (.branch 5 1 (.branch 1 10 .skip (.branch 6 3 .skip (.bad r1324))) (.branch 6 3 (.branch 1 8 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r1066))) (.bad r956))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 10 .skip (.bad r1422)) (.bad r1066))) (.bad r956))) (.bad r1193))) (.bad r847))))
theorem valid1589 : node1589.valid ![0,6,3,0,0,0,0] ![0,10,3,0,0,4,3]=true := by decide +kernel
def node1590 : Tree := (.branch 4 2 (.branch 5 1 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 .skip (.bad r613))) (.bad r957))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r493))) (.branch 6 1 (.branch 4 5 .skip (.bad r615)) (.bad r945))) (.bad r736)) (.bad r848))) (.bad r171)) (.bad r944)))
theorem valid1590 : node1590.valid ![0,6,3,0,1,0,0] ![0,6,3,0,5,3,3]=true := by decide +kernel
def node1591 : Tree := (.branch 6 3 (.branch 4 5 (.branch 1 8 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r613)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r945))) (.branch 5 1 (.branch 6 1 .skip (.bad r849)) (.bad r1078))) (.bad r736)) (.bad r848))) (.bad r944))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r1194)))) (.branch 6 2 (.branch 6 1 (.branch 1 9 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r848)) (.bad r1078)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r1425))) (.bad r1327))) (.bad r1325))) (.branch 5 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r849)) (.bad r1326))) (.bad r1197))) (.bad r1196))) (.bad r1195))) (.bad r1079)) (.bad r1067))
theorem valid1591 : node1591.valid ![0,7,3,0,1,0,0] ![0,10,3,0,5,3,3]=true := by decide +kernel
def node1592 : Tree := .branch 1 7 node1590 node1591
theorem valid1592 : node1592.valid ![0,6,3,0,1,0,0] ![0,10,3,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1590,valid1591⟩
def node1593 : Tree := (.bad r734)
theorem valid1593 : node1593.valid ![0,6,3,0,1,4,0] ![0,10,3,0,5,4,3]=true := by decide +kernel
def node1594 : Tree := .branch 5 4 node1592 node1593
theorem valid1594 : node1594.valid ![0,6,3,0,1,0,0] ![0,10,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1592,valid1593⟩
def node1595 : Tree := .branch 4 1 node1589 node1594
theorem valid1595 : node1595.valid ![0,6,3,0,0,0,0] ![0,10,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1589,valid1594⟩
def node1596 : Tree := .branch 1 6 node1588 node1595
theorem valid1596 : node1596.valid ![0,5,3,0,0,0,0] ![0,10,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1588,valid1595⟩
def node1597 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 5 4 (.branch 0 5 .skip (.bad r3368)) (.bad r169))) (.bad r1669))) (.bad r847))))
theorem valid1597 : node1597.valid ![1,5,3,0,0,0,0] ![5,5,3,0,0,4,3]=true := by decide +kernel
def node1598 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r613)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r615))) (.bad r849))) (.bad r736)) (.bad r848))) (.bad r1613))) (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 0 4 (.branch 5 2 .skip (.bad r170)) (.bad r3370))) (.bad r613)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r493))) (.branch 6 1 (.branch 4 5 .skip (.bad r615)) (.bad r1614))) (.bad r736)) (.bad r848))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 4 5 .skip (.bad r3373))) (.bad r849))) (.branch 4 4 (.branch 6 1 .skip (.bad r1614)) (.bad r2718))) (.bad r736)) (.bad r848)))) (.bad r1613)))) (.bad r734))
theorem valid1598 : node1598.valid ![1,5,3,0,1,0,0] ![5,5,3,0,5,4,2]=true := by decide +kernel
def node1599 : Tree := (.bad r1670)
theorem valid1599 : node1599.valid ![1,5,3,0,1,0,3] ![5,5,3,0,5,4,3]=true := by decide +kernel
def node1600 : Tree := .branch 6 3 node1598 node1599
theorem valid1600 : node1600.valid ![1,5,3,0,1,0,0] ![5,5,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1598,valid1599⟩
def node1601 : Tree := .branch 4 1 node1597 node1600
theorem valid1601 : node1601.valid ![1,5,3,0,0,0,0] ![5,5,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1597,valid1600⟩
def node1602 : Tree := (.branch 0 2 (.branch 1 7 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r847)) (.bad r956)))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 1 8 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r847)) (.bad r1066)))) (.branch 1 9 (.branch 5 1 .skip (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r847)) (.bad r1066)))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1423))) (.bad r1948))) (.bad r1324)))) (.bad r956))) (.bad r1826))) (.branch 1 10 (.branch 5 1 (.branch 6 3 .skip (.branch 1 8 (.branch 0 5 .skip (.bad r4060)) (.bad r2426))) (.branch 6 3 (.branch 0 3 (.branch 1 7 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 .skip (.branch 6 2 .skip (.bad r1669))) (.bad r956))) (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 1 9 .skip (.bad r1948)) (.bad r1066))) (.bad r956))) (.bad r1826))) (.branch 1 9 (.branch 5 4 (.branch 6 1 .skip (.branch 5 3 (.branch 5 2 (.branch 1 8 .skip (.branch 0 4 .skip .skip)) (.branch 6 2 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1669))) (.bad r956))) (.bad r2770)) .skip)) (.bad r847))) .skip))
theorem valid1602 : node1602.valid ![1,6,3,0,0,0,0] ![5,10,3,0,0,4,3]=true := by decide +kernel
def node1603 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r613)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r849))) (.branch 4 4 (.branch 6 1 .skip (.bad r945)) (.bad r1753))) (.bad r736)) (.bad r848))) (.bad r944)))
theorem valid1603 : node1603.valid ![1,6,3,0,1,0,0] ![1,6,3,0,5,3,2]=true := by decide +kernel
def node1604 : Tree := (.branch 4 5 (.branch 1 8 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r957))) (.bad r1827))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r848)) (.bad r1078)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r735)) (.bad r945))) (.bad r849))) (.bad r944)) (.bad r1828))) (.branch 5 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.branch 5 1 (.branch 1 10 .skip (.bad r1424)) (.bad r957))) (.bad r1194))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 (.branch 1 10 .skip (.branch 4 4 .skip (.bad r1425))) (.bad r1898))) (.branch 6 1 (.branch 4 3 .skip (.branch 1 9 (.branch 4 4 .skip (.bad r1078)) (.bad r1327))) (.bad r1197))) (.bad r1196)) (.bad r1897))) (.bad r1195))) (.bad r1079))
theorem valid1604 : node1604.valid ![1,7,3,0,1,0,0] ![1,10,3,0,5,3,2]=true := by decide +kernel
def node1605 : Tree := .branch 1 7 node1603 node1604
theorem valid1605 : node1605.valid ![1,6,3,0,1,0,0] ![1,10,3,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1603,valid1604⟩
def node1606 : Tree := (.branch 1 7 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r613)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r614)) (.bad r735)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r945))) (.branch 5 1 (.branch 6 1 .skip (.bad r849)) (.bad r1753))) (.bad r736)) (.bad r848))) (.bad r944))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r1827)))) (.branch 6 2 (.branch 6 1 (.branch 1 8 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r848)) (.bad r1078)))) (.branch 5 2 (.branch 4 3 .skip (.branch 5 1 (.branch 1 9 .skip (.branch 4 4 .skip (.bad r1949))) (.bad r2427))) (.bad r1897))) (.branch 5 1 (.branch 4 3 .skip (.branch 1 8 (.branch 4 4 .skip (.bad r849)) (.bad r1898))) (.bad r2380))) (.bad r1828))) (.bad r2379)))
theorem valid1606 : node1606.valid ![2,6,3,0,1,0,0] ![2,9,3,0,4,3,2]=true := by decide +kernel
def node1607 : Tree := (.branch 1 9 (.branch 4 2 (.branch 5 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2379)) (.bad r3485))) (.bad r2771))) (.bad r957))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 0 4 (.branch 5 1 .skip (.branch 4 4 (.branch 4 3 (.branch 1 8 .skip (.branch 5 2 .skip (.bad r1897))) (.branch 5 2 (.branch 1 8 .skip (.bad r2427)) (.bad r848))) (.bad r1753))) (.branch 1 8 (.branch 5 1 .skip (.branch 5 2 (.branch 4 3 .skip (.branch 1 7 (.branch 4 4 .skip (.bad r1753)) (.bad r3576))) (.bad r3487))) .skip)) (.branch 4 4 (.branch 5 2 (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2380)) (.bad r3486))) (.branch 0 4 (.branch 1 7 (.branch 5 1 .skip (.bad r945)) (.bad r2832)) (.bad r3488))) (.bad r735)) (.bad r849))) (.bad r944)) (.bad r2772))) .skip)
theorem valid1607 : node1607.valid ![3,6,3,0,1,0,0] ![5,9,3,0,4,3,2]=true := by decide +kernel
def node1608 : Tree := .branch 0 3 node1606 node1607
theorem valid1608 : node1608.valid ![2,6,3,0,1,0,0] ![5,9,3,0,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1606,valid1607⟩
def node1609 : Tree := (.bad r2336)
theorem valid1609 : node1609.valid ![2,6,3,0,5,0,0] ![5,9,3,0,5,3,2]=true := by decide +kernel
def node1610 : Tree := .branch 4 5 node1608 node1609
theorem valid1610 : node1610.valid ![2,6,3,0,1,0,0] ![5,9,3,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1608,valid1609⟩
def node1611 : Tree := .skip
theorem valid1611 : node1611.valid ![2,10,3,0,1,0,0] ![5,10,3,0,5,3,2]=true := by decide +kernel
def node1612 : Tree := .branch 1 10 node1610 node1611
theorem valid1612 : node1612.valid ![2,6,3,0,1,0,0] ![5,10,3,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1610,valid1611⟩
def node1613 : Tree := .branch 0 2 node1605 node1612
theorem valid1613 : node1613.valid ![1,6,3,0,1,0,0] ![5,10,3,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1605,valid1612⟩
def node1614 : Tree := (.bad r734)
theorem valid1614 : node1614.valid ![1,6,3,0,1,4,0] ![5,10,3,0,5,4,2]=true := by decide +kernel
def node1615 : Tree := .branch 5 4 node1613 node1614
theorem valid1615 : node1615.valid ![1,6,3,0,1,0,0] ![5,10,3,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1613,valid1614⟩
def node1616 : Tree := (.bad r1670)
theorem valid1616 : node1616.valid ![1,6,3,0,1,0,3] ![5,10,3,0,5,4,3]=true := by decide +kernel
def node1617 : Tree := .branch 6 3 node1615 node1616
theorem valid1617 : node1617.valid ![1,6,3,0,1,0,0] ![5,10,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1615,valid1616⟩
def node1618 : Tree := .branch 4 1 node1602 node1617
theorem valid1618 : node1618.valid ![1,6,3,0,0,0,0] ![5,10,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1602,valid1617⟩
def node1619 : Tree := .branch 1 6 node1601 node1618
theorem valid1619 : node1619.valid ![1,5,3,0,0,0,0] ![5,10,3,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1601,valid1618⟩

end
end Profile60
