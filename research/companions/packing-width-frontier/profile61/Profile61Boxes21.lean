import Profile61Boxes20
import Profile61Rows0
import Profile61Rows1
import Profile61Rows17
import Profile61Rows18
import Profile61Rows24
import Profile61Rows29
import Profile61Rows33
import Profile61Rows37
import Profile61Rows4
import Profile61Rows5
import Profile61Rows7
import Profile61Tree

namespace Profile61
noncomputable section
open CountProfiles FifthWitness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def node1890 : Tree := .branch 0 2 node1884 node1889
theorem valid1890 : node1890.valid ![1,2,1,2,2,0,0,0] ![5,2,1,2,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1884,valid1889⟩
def node1891 : Tree := (.bad r114)
theorem valid1891 : node1891.valid ![1,2,1,2,2,4,0,0] ![5,2,1,2,6,4,2,2]=true := by decide +kernel
def node1892 : Tree := .branch 5 4 node1890 node1891
theorem valid1892 : node1892.valid ![1,2,1,2,2,0,0,0] ![5,2,1,2,6,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1890,valid1891⟩
def node1893 : Tree := (.bad r111)
theorem valid1893 : node1893.valid ![1,2,1,2,2,0,3,0] ![5,2,1,2,6,4,3,2]=true := by decide +kernel
def node1894 : Tree := .branch 6 3 node1892 node1893
theorem valid1894 : node1894.valid ![1,2,1,2,2,0,0,0] ![5,2,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1892,valid1893⟩
def node1895 : Tree := .branch 4 2 node1883 node1894
theorem valid1895 : node1895.valid ![1,2,1,2,1,0,0,0] ![5,2,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1883,valid1894⟩
def node1896 : Tree := .branch 0 1 node1880 node1895
theorem valid1896 : node1896.valid ![0,2,1,2,1,0,0,0] ![5,2,1,2,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1880,valid1895⟩
def node1897 : Tree := (.bad r105)
theorem valid1897 : node1897.valid ![0,2,1,2,1,0,0,3] ![5,2,1,2,6,4,3,3]=true := by decide +kernel
def node1898 : Tree := .branch 7 3 node1896 node1897
theorem valid1898 : node1898.valid ![0,2,1,2,1,0,0,0] ![5,2,1,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1896,valid1897⟩
def node1899 : Tree := .branch 4 1 node1879 node1898
theorem valid1899 : node1899.valid ![0,2,1,2,0,0,0,0] ![5,2,1,2,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1879,valid1898⟩
def node1900 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r99))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r250))) (.bad r127)) (.bad r249))) (.bad r126))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r108))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r252))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 6 1 .skip (.branch 5 2 (.branch 7 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r137))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r256)) (.bad r882))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r255))) (.bad r139)) (.bad r881))) (.bad r254)) (.bad r253))) (.bad r134)) (.bad r251)))
theorem valid1900 : node1900.valid ![0,2,1,3,0,0,0,0] ![0,2,1,3,5,4,3,2]=true := by decide +kernel
def node1901 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r98))) (.branch 6 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r125))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r250))) (.bad r127)) (.bad r249))) (.bad r126))) (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r98)) (.bad r99)))) (.branch 6 3 (.branch 0 3 (.branch 5 2 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r101))) (.branch 6 2 (.branch 7 2 (.branch 5 3 .skip (.branch 7 1 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r104))) (.bad r250))) (.bad r127)) (.bad r249))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r101)) (.bad r125)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 3 .skip (.bad r250))) (.branch 5 3 (.branch 7 1 .skip (.bad r128)) (.bad r4533))) (.bad r127)) (.bad r249)))) (.bad r126))))
theorem valid1901 : node1901.valid ![1,2,1,3,0,0,0,0] ![5,2,1,3,0,4,3,2]=true := by decide +kernel
def node1902 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r252))) (.bad r132))) (.branch 7 2 (.branch 5 3 (.branch 4 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r135))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r882))) (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.bad r143)) (.bad r140)) (.bad r255))) (.bad r139)) (.bad r881))) (.bad r254)) (.bad r253)))
theorem valid1902 : node1902.valid ![1,2,1,3,1,0,0,0] ![1,2,1,3,5,3,2,2]=true := by decide +kernel
def node1903 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r131))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r108)) (.bad r133)))) (.branch 6 1 (.branch 5 3 .skip (.bad r109)) (.bad r252))) (.bad r132))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 3 .skip (.branch 7 1 .skip (.bad r109))) (.branch 7 1 (.branch 5 3 .skip (.bad r133)) (.bad r252))) (.bad r132)) (.bad r4534))))
theorem valid1903 : node1903.valid ![2,2,1,3,1,0,0,0] ![5,2,1,3,1,3,2,2]=true := by decide +kernel
def node1904 : Tree := (.branch 7 2 (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r110)) (.bad r113))) (.bad r136))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 5 .skip (.branch 7 1 .skip (.bad r121))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r882))) (.branch 4 4 (.branch 7 1 .skip (.bad r140)) (.bad r3699))) (.bad r139)) (.bad r881))) (.branch 4 3 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r135)) (.bad r137)))) (.branch 6 1 (.branch 5 2 .skip (.bad r136)) (.bad r4536))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 4 .skip (.bad r256))) (.branch 4 4 (.branch 7 1 .skip (.bad r138)) (.bad r882))) (.branch 4 4 (.branch 6 1 (.branch 7 1 .skip (.bad r140)) (.bad r255)) (.bad r3699))) (.bad r139)) (.bad r881)))) (.bad r254)) (.bad r253))
theorem valid1904 : node1904.valid ![2,2,1,3,2,0,0,0] ![5,2,1,3,5,3,2,2]=true := by decide +kernel
def node1905 : Tree := .branch 4 2 node1903 node1904
theorem valid1905 : node1905.valid ![2,2,1,3,1,0,0,0] ![5,2,1,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1903,valid1904⟩
def node1906 : Tree := .branch 0 2 node1902 node1905
theorem valid1906 : node1906.valid ![1,2,1,3,1,0,0,0] ![5,2,1,3,5,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1902,valid1905⟩
def node1907 : Tree := (.bad r134)
theorem valid1907 : node1907.valid ![1,2,1,3,1,4,0,0] ![5,2,1,3,5,4,2,2]=true := by decide +kernel
def node1908 : Tree := .branch 5 4 node1906 node1907
theorem valid1908 : node1908.valid ![1,2,1,3,1,0,0,0] ![5,2,1,3,5,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1906,valid1907⟩
def node1909 : Tree := (.bad r251)
theorem valid1909 : node1909.valid ![1,2,1,3,1,0,3,0] ![5,2,1,3,5,4,3,2]=true := by decide +kernel
def node1910 : Tree := .branch 6 3 node1908 node1909
theorem valid1910 : node1910.valid ![1,2,1,3,1,0,0,0] ![5,2,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1908,valid1909⟩
def node1911 : Tree := .branch 4 1 node1901 node1910
theorem valid1911 : node1911.valid ![1,2,1,3,0,0,0,0] ![5,2,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1901,valid1910⟩
def node1912 : Tree := .branch 0 1 node1900 node1911
theorem valid1912 : node1912.valid ![0,2,1,3,0,0,0,0] ![5,2,1,3,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1900,valid1911⟩
def node1913 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r126)) (.bad r148))) (.bad r259))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r132)) (.bad r152))) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 3 .skip (.bad r157))) (.branch 4 3 (.branch 5 1 .skip (.bad r263)) (.bad r885))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r884))) (.bad r153)) (.bad r262))) (.bad r149)) (.bad r883)))
theorem valid1913 : node1913.valid ![0,2,1,4,0,0,0,0] ![0,2,1,4,4,3,3,2]=true := by decide +kernel
def node1914 : Tree := (.branch 4 1 (.branch 5 1 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r145))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r266)) (.bad r886))) (.bad r163)) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.bad r703))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r888))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r269)) (.bad r267))) (.bad r168)) (.bad r166)) (.bad r887)))
theorem valid1914 : node1914.valid ![0,2,1,5,0,0,0,0] ![0,2,1,5,3,3,2,2]=true := by decide +kernel
def node1915 : Tree := (.branch 7 2 (.branch 5 3 (.branch 3 7 (.branch 4 1 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 6 1 (.branch 5 2 .skip (.bad r176)) (.bad r890))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 3 .skip (.branch 7 1 .skip (.bad r172))) (.branch 4 2 (.branch 7 1 .skip (.bad r178)) (.bad r705))) (.branch 4 2 (.branch 7 1 .skip (.bad r180)) (.bad r891))) (.bad r179)) (.bad r704))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.branch 4 2 .skip (.bad r201))) (.branch 3 8 (.branch 4 1 .skip (.bad r707)) (.bad r894))) (.branch 4 1 (.branch 7 1 (.branch 3 9 .skip (.bad r283)) (.bad r185)) (.bad r893))) (.branch 6 1 (.branch 7 1 (.branch 3 9 (.branch 4 1 .skip (.branch 3 8 (.branch 4 2 .skip (.bad r277)) (.bad r281))) (.bad r709)) (.bad r276)) (.bad r706))) (.bad r278)) (.bad r275)) (.bad r892))) (.bad r271)) (.bad r270))
theorem valid1915 : node1915.valid ![0,2,1,6,0,0,0,0] ![0,2,1,9,3,3,2,2]=true := by decide +kernel
def node1916 : Tree := .branch 3 6 node1914 node1915
theorem valid1916 : node1916.valid ![0,2,1,5,0,0,0,0] ![0,2,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1914,valid1915⟩
def node1917 : Tree := (.bad r889)
theorem valid1917 : node1917.valid ![0,2,1,5,4,0,0,0] ![0,2,1,9,4,3,2,2]=true := by decide +kernel
def node1918 : Tree := .branch 4 4 node1916 node1917
theorem valid1918 : node1918.valid ![0,2,1,5,0,0,0,0] ![0,2,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1916,valid1917⟩
def node1919 : Tree := (.bad r162)
theorem valid1919 : node1919.valid ![0,2,1,5,0,0,3,0] ![0,2,1,9,4,3,3,2]=true := by decide +kernel
def node1920 : Tree := .branch 6 3 node1918 node1919
theorem valid1920 : node1920.valid ![0,2,1,5,0,0,0,0] ![0,2,1,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1918,valid1919⟩
def node1921 : Tree := .branch 3 5 node1913 node1920
theorem valid1921 : node1921.valid ![0,2,1,4,0,0,0,0] ![0,2,1,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1913,valid1920⟩
def node1922 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r146))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r147))) (.bad r126)) (.bad r259))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r157)) (.bad r264)))) (.branch 4 3 (.branch 5 1 .skip (.bad r263)) (.bad r885))) (.branch 5 1 (.branch 7 1 (.branch 4 4 .skip (.bad r159)) (.bad r154)) (.bad r884))) (.bad r153)) (.bad r262))) (.bad r149)) (.bad r883)))
theorem valid1922 : node1922.valid ![1,2,1,4,0,0,0,0] ![1,2,1,4,4,3,3,2]=true := by decide +kernel
def node1923 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r258))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r125)) (.bad r128))) (.bad r147))) (.bad r126)) (.bad r259))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r258)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r146)) (.bad r148)))) (.branch 6 1 (.branch 5 3 .skip (.bad r147)) (.bad r4538))) (.bad r259))) (.bad r4537)))
theorem valid1923 : node1923.valid ![2,2,1,4,0,0,0,0] ![5,2,1,4,0,3,3,2]=true := by decide +kernel
def node1924 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r130)) (.bad r131)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r132)) (.bad r150)) (.bad r152))) (.bad r151))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 7 1 .skip (.bad r158))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r3701))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r264)) (.bad r263)) (.bad r884))) (.bad r153)) (.bad r262)) (.bad r3700))) (.branch 7 2 (.branch 4 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r151)) (.bad r261)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r131)) (.bad r150))) (.bad r152))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 3 .skip (.bad r885))) (.branch 4 3 (.branch 7 1 .skip (.bad r154)) (.bad r3701))) (.branch 6 1 (.branch 7 1 (.branch 4 4 .skip (.bad r264)) (.bad r263)) (.bad r884))) (.bad r262)) (.bad r3700))) (.bad r4539))) (.bad r149)) (.bad r883))
theorem valid1924 : node1924.valid ![2,2,1,4,1,0,0,0] ![5,2,1,4,4,3,3,2]=true := by decide +kernel
def node1925 : Tree := .branch 4 1 node1923 node1924
theorem valid1925 : node1925.valid ![2,2,1,4,0,0,0,0] ![5,2,1,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1923,valid1924⟩
def node1926 : Tree := .branch 0 2 node1922 node1925
theorem valid1926 : node1926.valid ![1,2,1,4,0,0,0,0] ![5,2,1,4,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1922,valid1925⟩
def node1927 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 .skip (.branch 6 1 (.branch 7 1 .skip (.bad r266)) (.bad r886))) (.bad r163)) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 5 3 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r268))) (.branch 5 1 (.branch 4 3 .skip (.bad r172)) (.bad r888))) (.branch 7 1 (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r167)) (.bad r171))) (.bad r269)) (.bad r267))) (.bad r168)) (.bad r166)) (.bad r887)))
theorem valid1927 : node1927.valid ![1,2,1,5,0,0,0,0] ![1,2,1,5,3,3,2,2]=true := by decide +kernel
def node1928 : Tree := (.branch 7 2 (.branch 4 3 (.branch 5 3 (.branch 3 7 (.branch 7 1 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r175)) (.bad r177)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.bad r179)) (.bad r272)) (.bad r705))) (.bad r704))) (.branch 6 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r176)) (.bad r180))) (.bad r273)) (.bad r890))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 3 8 .skip (.bad r708))) (.branch 3 8 (.branch 4 1 .skip (.bad r707)) (.bad r894))) (.branch 3 8 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r893)) (.bad r2706))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r709)) (.bad r276)) (.bad r706)) (.bad r2705))) (.bad r275)) (.bad r892))) (.bad r271)) (.bad r2704)) (.bad r270))
theorem valid1928 : node1928.valid ![1,2,1,6,0,0,0,0] ![1,2,1,9,3,3,2,2]=true := by decide +kernel
def node1929 : Tree := .branch 3 6 node1927 node1928
theorem valid1929 : node1929.valid ![1,2,1,5,0,0,0,0] ![1,2,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1927,valid1928⟩
def node1930 : Tree := (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r268)) (.bad r703)))) (.branch 4 2 (.branch 5 1 .skip (.bad r888)) (.bad r3704))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r269)) (.bad r267)) (.bad r3703))) (.bad r166)) (.bad r887)))
theorem valid1930 : node1930.valid ![2,2,1,5,0,0,0,0] ![2,2,1,5,3,2,2,2]=true := by decide +kernel
def node1931 : Tree := (.branch 4 1 (.branch 0 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r163)) (.bad r164)) (.bad r266))) (.bad r265))) (.branch 0 5 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r145)) (.bad r161)))) (.branch 6 2 (.branch 7 2 (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.bad r164))) (.branch 6 1 (.branch 7 1 .skip (.bad r266)) (.bad r886))) (.bad r163)) (.bad r265))) (.branch 7 2 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r265)) (.bad r886)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r161)) (.bad r164))) (.bad r266))) (.bad r6578)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r268)) (.bad r703)))) (.branch 4 2 (.branch 5 1 .skip (.bad r888)) (.bad r3704))) (.branch 5 1 (.branch 7 1 (.branch 4 3 .skip (.bad r269)) (.bad r267)) (.bad r3703))) (.bad r166)) (.bad r887)))
theorem valid1931 : node1931.valid ![3,2,1,5,0,0,0,0] ![5,2,1,5,3,2,2,2]=true := by decide +kernel
def node1932 : Tree := .branch 0 3 node1930 node1931
theorem valid1932 : node1932.valid ![2,2,1,5,0,0,0,0] ![5,2,1,5,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1930,valid1931⟩
def node1933 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 1 .skip (.bad r704))) (.branch 5 1 (.branch 4 2 .skip (.bad r273)) (.bad r3706))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r272))) (.bad r705)) (.bad r890))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.bad r708)) (.bad r2654)))) (.branch 3 8 (.branch 4 1 .skip (.bad r707)) (.bad r894))) (.branch 3 8 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r893)) (.bad r2706))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 9 .skip (.bad r709)) (.bad r276)) (.bad r706)) (.bad r2705))) (.bad r892)))
theorem valid1933 : node1933.valid ![2,2,1,6,0,0,0,0] ![2,2,1,9,2,2,1,1]=true := by decide +kernel
def node1934 : Tree := (.branch 3 7 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r704)) (.bad r891)))) (.branch 5 1 (.branch 4 2 .skip (.bad r273)) (.bad r3706))) (.branch 7 1 (.branch 4 2 (.branch 5 1 .skip (.branch 0 4 (.branch 4 1 (.branch 5 2 .skip (.bad r177)) (.bad r272)) (.bad r5272))) (.bad r705)) (.bad r890))) (.branch 5 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 1 .skip (.branch 3 9 (.branch 4 2 .skip (.branch 0 4 (.branch 3 8 .skip (.bad r708)) (.bad r5274))) (.bad r2654))) (.branch 3 8 (.branch 4 1 .skip (.bad r707)) (.bad r894))) (.branch 3 8 (.branch 4 1 (.branch 7 1 .skip (.bad r185)) (.bad r893)) (.bad r2706))) (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 3 8 .skip (.branch 0 4 (.branch 3 9 .skip (.bad r709)) (.bad r5275))) (.bad r276)) (.bad r706)) (.bad r2705))) (.bad r892)))
theorem valid1934 : node1934.valid ![3,2,1,6,0,0,0,0] ![5,2,1,9,2,2,1,1]=true := by decide +kernel
def node1935 : Tree := .branch 0 3 node1933 node1934
theorem valid1935 : node1935.valid ![2,2,1,6,0,0,0,0] ![5,2,1,9,2,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1933,valid1934⟩
def node1936 : Tree := (.bad r2704)
theorem valid1936 : node1936.valid ![2,2,1,6,3,0,0,0] ![5,2,1,9,3,2,1,1]=true := by decide +kernel
def node1937 : Tree := .branch 4 3 node1935 node1936
theorem valid1937 : node1937.valid ![2,2,1,6,0,0,0,0] ![5,2,1,9,3,2,1,1]=true := Bool.and_eq_true_iff.mpr ⟨valid1935,valid1936⟩
def node1938 : Tree := (.bad r270)
theorem valid1938 : node1938.valid ![2,2,1,6,0,0,0,2] ![5,2,1,9,3,2,1,2]=true := by decide +kernel
def node1939 : Tree := .branch 7 2 node1937 node1938
theorem valid1939 : node1939.valid ![2,2,1,6,0,0,0,0] ![5,2,1,9,3,2,1,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1937,valid1938⟩
def node1940 : Tree := (.bad r3705)
theorem valid1940 : node1940.valid ![2,2,1,6,0,0,2,0] ![5,2,1,9,3,2,2,2]=true := by decide +kernel
def node1941 : Tree := .branch 6 2 node1939 node1940
theorem valid1941 : node1941.valid ![2,2,1,6,0,0,0,0] ![5,2,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1939,valid1940⟩
def node1942 : Tree := .branch 3 6 node1932 node1941
theorem valid1942 : node1942.valid ![2,2,1,5,0,0,0,0] ![5,2,1,9,3,2,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1932,valid1941⟩
def node1943 : Tree := (.bad r3702)
theorem valid1943 : node1943.valid ![2,2,1,5,0,3,0,0] ![5,2,1,9,3,3,2,2]=true := by decide +kernel
def node1944 : Tree := .branch 5 3 node1942 node1943
theorem valid1944 : node1944.valid ![2,2,1,5,0,0,0,0] ![5,2,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1942,valid1943⟩
def node1945 : Tree := .branch 0 2 node1929 node1944
theorem valid1945 : node1945.valid ![1,2,1,5,0,0,0,0] ![5,2,1,9,3,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1929,valid1944⟩
def node1946 : Tree := (.bad r889)
theorem valid1946 : node1946.valid ![1,2,1,5,4,0,0,0] ![5,2,1,9,4,3,2,2]=true := by decide +kernel
def node1947 : Tree := .branch 4 4 node1945 node1946
theorem valid1947 : node1947.valid ![1,2,1,5,0,0,0,0] ![5,2,1,9,4,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1945,valid1946⟩
def node1948 : Tree := (.bad r162)
theorem valid1948 : node1948.valid ![1,2,1,5,0,0,3,0] ![5,2,1,9,4,3,3,2]=true := by decide +kernel
def node1949 : Tree := .branch 6 3 node1947 node1948
theorem valid1949 : node1949.valid ![1,2,1,5,0,0,0,0] ![5,2,1,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1947,valid1948⟩
def node1950 : Tree := .branch 3 5 node1926 node1949
theorem valid1950 : node1950.valid ![1,2,1,4,0,0,0,0] ![5,2,1,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1926,valid1949⟩
def node1951 : Tree := .branch 0 1 node1921 node1950
theorem valid1951 : node1951.valid ![0,2,1,4,0,0,0,0] ![5,2,1,9,4,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1921,valid1950⟩
def node1952 : Tree := (.bad r702)
theorem valid1952 : node1952.valid ![0,2,1,4,5,0,0,0] ![5,2,1,9,5,3,3,2]=true := by decide +kernel
def node1953 : Tree := .branch 4 5 node1951 node1952
theorem valid1953 : node1953.valid ![0,2,1,4,0,0,0,0] ![5,2,1,9,5,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1951,valid1952⟩
def node1954 : Tree := (.bad r260)
theorem valid1954 : node1954.valid ![0,2,1,4,0,4,0,0] ![5,2,1,9,5,4,3,2]=true := by decide +kernel
def node1955 : Tree := .branch 5 4 node1953 node1954
theorem valid1955 : node1955.valid ![0,2,1,4,0,0,0,0] ![5,2,1,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1953,valid1954⟩
def node1956 : Tree := .branch 3 4 node1912 node1955
theorem valid1956 : node1956.valid ![0,2,1,3,0,0,0,0] ![5,2,1,9,5,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1912,valid1955⟩
def node1957 : Tree := (.bad r257)
theorem valid1957 : node1957.valid ![0,2,1,3,6,0,0,0] ![5,2,1,9,6,4,3,2]=true := by decide +kernel
def node1958 : Tree := .branch 4 6 node1956 node1957
theorem valid1958 : node1958.valid ![0,2,1,3,0,0,0,0] ![5,2,1,9,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1956,valid1957⟩
def node1959 : Tree := (.bad r248)
theorem valid1959 : node1959.valid ![0,2,1,3,0,0,0,3] ![5,2,1,9,6,4,3,3]=true := by decide +kernel
def node1960 : Tree := .branch 7 3 node1958 node1959
theorem valid1960 : node1960.valid ![0,2,1,3,0,0,0,0] ![5,2,1,9,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1958,valid1959⟩
def node1961 : Tree := .branch 3 3 node1899 node1960
theorem valid1961 : node1961.valid ![0,2,1,2,0,0,0,0] ![5,2,1,9,6,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1899,valid1960⟩
def node1962 : Tree := (.bad r240)
theorem valid1962 : node1962.valid ![0,2,1,2,0,5,0,0] ![5,2,1,9,6,5,3,3]=true := by decide +kernel
def node1963 : Tree := .branch 5 5 node1961 node1962
theorem valid1963 : node1963.valid ![0,2,1,2,0,0,0,0] ![5,2,1,9,6,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1961,valid1962⟩
def node1964 : Tree := (.bad r237)
theorem valid1964 : node1964.valid ![0,2,1,2,0,0,4,0] ![5,2,1,9,6,5,4,3]=true := by decide +kernel
def node1965 : Tree := .branch 6 4 node1963 node1964
theorem valid1965 : node1965.valid ![0,2,1,2,0,0,0,0] ![5,2,1,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1963,valid1964⟩
def node1966 : Tree := .branch 3 2 node1876 node1965
theorem valid1966 : node1966.valid ![0,2,1,1,0,0,0,0] ![5,2,1,9,6,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1876,valid1965⟩
def node1967 : Tree := (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 5 2 (.branch 6 3 .skip (.branch 7 1 .skip (.bad r9))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r227))) (.bad r71)) (.bad r226))) (.bad r70))) (.bad r68)) (.bad r225)))
theorem valid1967 : node1967.valid ![0,3,1,1,0,0,0,0] ![0,3,1,1,0,5,4,3]=true := by decide +kernel
def node1968 : Tree := (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 (.branch 6 4 .skip (.branch 7 1 .skip (.bad r4))) (.bad r224))) (.branch 7 3 (.branch 6 4 (.branch 0 2 (.branch 5 2 (.branch 7 2 .skip (.branch 6 2 .skip (.bad r8))) (.branch 6 3 (.branch 5 3 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r69))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r227))) (.bad r71)) (.bad r226))) (.bad r70))) (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.bad r8)) (.bad r9)))) (.branch 6 3 (.branch 0 3 (.branch 5 3 (.branch 7 2 .skip (.branch 6 1 .skip (.bad r11))) (.branch 6 2 (.branch 7 2 (.branch 5 4 .skip (.branch 7 1 (.branch 5 5 .skip (.branch 6 1 .skip (.bad r19))) (.bad r227))) (.bad r71)) (.bad r226))) (.branch 5 3 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r11)) (.bad r69)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 .skip (.branch 5 4 .skip (.bad r227))) (.branch 5 4 (.branch 7 1 .skip (.bad r72)) (.bad r4617))) (.bad r71)) (.bad r226)))) (.bad r70)))) (.bad r68)) (.bad r225)))
theorem valid1968 : node1968.valid ![1,3,1,1,0,0,0,0] ![5,3,1,1,0,5,4,3]=true := by decide +kernel
def node1969 : Tree := .branch 0 1 node1967 node1968
theorem valid1969 : node1969.valid ![0,3,1,1,0,0,0,0] ![5,3,1,1,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1967,valid1968⟩
def node1970 : Tree := (.branch 4 2 (.branch 5 1 (.branch 6 2 .skip (.branch 7 2 .skip (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 7 1 (.branch 6 2 .skip (.branch 5 3 .skip (.bad r30))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r229))) (.bad r78))) (.bad r24)) (.bad r228))) (.branch 7 3 (.branch 5 4 (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 1 .skip (.branch 5 3 (.branch 6 3 (.branch 7 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r37)) (.bad r85))) (.bad r231))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 7 2 .skip (.bad r45)) (.bad r89))) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 5 2 .skip (.branch 4 5 .skip (.bad r94))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r1071))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r1070))) (.bad r90)) (.bad r234))) (.bad r86)) (.bad r1069))) (.bad r232)) (.bad r81)))
theorem valid1970 : node1970.valid ![0,3,1,1,1,0,0,0] ![0,3,1,1,6,4,3,3]=true := by decide +kernel
def node1971 : Tree := (.branch 0 2 (.branch 5 1 (.branch 7 2 .skip (.branch 6 2 (.branch 6 1 .skip (.branch 7 3 .skip (.bad r22))) (.bad r23))) (.branch 6 3 (.branch 7 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r229))) (.bad r78))) (.bad r24)) (.bad r228))) (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 3 (.branch 7 2 .skip (.branch 6 2 (.branch 7 3 .skip (.bad r22)) (.bad r23))) (.bad r74)))) (.branch 6 3 (.branch 7 3 (.branch 0 3 (.branch 5 2 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r77))) (.branch 7 2 (.branch 7 1 (.branch 5 3 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.bad r30)) (.bad r79)))) (.branch 6 1 (.branch 5 4 .skip (.bad r31)) (.bad r229))) (.bad r78))) (.branch 5 2 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r76)) (.bad r77)))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 5 4 .skip (.branch 7 1 .skip (.bad r31))) (.branch 7 1 (.branch 5 4 .skip (.bad r79)) (.bad r229))) (.bad r78)) (.bad r4618)))) (.bad r24)) (.bad r228))))
theorem valid1971 : node1971.valid ![1,3,1,1,1,0,0,0] ![5,3,1,1,1,4,3,3]=true := by decide +kernel
def node1972 : Tree := (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 6 2 .skip (.branch 5 2 .skip (.bad r83))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r84))) (.bad r37)) (.bad r231))) (.branch 5 3 (.branch 6 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 6 2 (.branch 7 2 (.branch 6 1 (.branch 7 1 (.branch 4 5 .skip (.branch 5 1 .skip (.branch 4 6 (.branch 5 2 .skip (.bad r94)) (.bad r236)))) (.branch 4 5 (.branch 5 1 .skip (.bad r235)) (.bad r1071))) (.branch 5 1 (.branch 7 1 (.branch 4 6 .skip (.bad r96)) (.bad r91)) (.bad r1070))) (.bad r90)) (.bad r234))) (.bad r86)) (.bad r1069)))
theorem valid1972 : node1972.valid ![1,3,1,1,2,0,0,0] ![1,3,1,1,6,3,3,2]=true := by decide +kernel
def node1973 : Tree := (.branch 0 3 (.branch 5 1 (.branch 6 2 .skip (.branch 7 1 .skip (.bad r230))) (.branch 7 2 (.branch 6 3 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 5 3 (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r36)) (.bad r39))) (.bad r84))) (.bad r37)) (.bad r231))) (.branch 6 3 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r82)) (.bad r230)))) (.branch 7 2 (.branch 7 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r83)) (.bad r85)))) (.branch 6 1 (.branch 5 3 .skip (.bad r84)) (.bad r4621))) (.bad r231))) (.bad r4620)))
theorem valid1973 : node1973.valid ![2,3,1,1,2,0,0,0] ![5,3,1,1,2,3,3,2]=true := by decide +kernel
def node1974 : Tree := (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 4 (.branch 5 1 (.branch 6 1 .skip (.branch 7 1 .skip (.branch 6 2 (.branch 7 2 .skip (.bad r43)) (.bad r44)))) (.branch 6 2 (.branch 7 1 .skip (.branch 5 2 (.branch 6 1 (.branch 7 2 .skip (.bad r45)) (.bad r87)) (.bad r89))) (.bad r88))) (.branch 5 2 (.branch 6 2 (.branch 7 2 (.branch 5 1 (.branch 6 1 (.branch 4 6 .skip (.branch 7 1 .skip (.bad r95))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r3789))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r1070))) (.bad r90)) (.bad r234)) (.bad r3788))) (.branch 7 2 (.branch 4 4 (.branch 7 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r88)) (.bad r233)))) (.branch 5 2 (.branch 6 1 .skip (.branch 5 1 (.branch 6 2 .skip (.bad r44)) (.bad r87))) (.bad r89))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 .skip (.branch 4 5 .skip (.bad r1071))) (.branch 4 5 (.branch 7 1 .skip (.bad r91)) (.bad r3789))) (.branch 6 1 (.branch 7 1 (.branch 4 6 .skip (.bad r236)) (.bad r235)) (.bad r1070))) (.bad r234)) (.bad r3788))) (.bad r4622))) (.bad r86)) (.bad r1069))
theorem valid1974 : node1974.valid ![2,3,1,1,3,0,0,0] ![5,3,1,1,6,3,3,2]=true := by decide +kernel
def node1975 : Tree := .branch 4 3 node1973 node1974
theorem valid1975 : node1975.valid ![2,3,1,1,2,0,0,0] ![5,3,1,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1973,valid1974⟩
def node1976 : Tree := .branch 0 2 node1972 node1975
theorem valid1976 : node1976.valid ![1,3,1,1,2,0,0,0] ![5,3,1,1,6,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1972,valid1975⟩
def node1977 : Tree := (.bad r232)
theorem valid1977 : node1977.valid ![1,3,1,1,2,4,0,0] ![5,3,1,1,6,4,3,2]=true := by decide +kernel
def node1978 : Tree := .branch 5 4 node1976 node1977
theorem valid1978 : node1978.valid ![1,3,1,1,2,0,0,0] ![5,3,1,1,6,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1976,valid1977⟩
def node1979 : Tree := (.bad r81)
theorem valid1979 : node1979.valid ![1,3,1,1,2,0,0,3] ![5,3,1,1,6,4,3,3]=true := by decide +kernel

end
end Profile61
