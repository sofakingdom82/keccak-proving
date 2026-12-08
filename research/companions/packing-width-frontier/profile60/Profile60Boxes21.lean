import Profile60Boxes20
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
def node1890 : Tree := .branch 0 2 node1886 node1889
theorem valid1890 : node1890.valid ![1,2,4,3,0,0,0] ![5,2,4,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1886,valid1889⟩
def node1891 : Tree := (.bad r394)
theorem valid1891 : node1891.valid ![1,2,4,3,4,0,0] ![5,2,4,7,4,2,2]=true := by decide +kernel
def node1892 : Tree := .branch 4 4 node1890 node1891
theorem valid1892 : node1892.valid ![1,2,4,3,0,0,0] ![5,2,4,7,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1890,valid1891⟩
def node1893 : Tree := (.bad r516)
theorem valid1893 : node1893.valid ![1,2,4,3,0,3,0] ![5,2,4,7,4,3,2]=true := by decide +kernel
def node1894 : Tree := .branch 5 3 node1892 node1893
theorem valid1894 : node1894.valid ![1,2,4,3,0,0,0] ![5,2,4,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1892,valid1893⟩
def node1895 : Tree := .branch 3 3 node1885 node1894
theorem valid1895 : node1895.valid ![1,2,4,2,0,0,0] ![5,2,4,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1885,valid1894⟩
def node1896 : Tree := .branch 0 1 node1884 node1895
theorem valid1896 : node1896.valid ![0,2,4,2,0,0,0] ![5,2,4,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1884,valid1895⟩
def node1897 : Tree := (.bad r216)
theorem valid1897 : node1897.valid ![0,2,4,2,5,0,0] ![5,2,4,7,5,3,2]=true := by decide +kernel
def node1898 : Tree := .branch 4 5 node1896 node1897
theorem valid1898 : node1898.valid ![0,2,4,2,0,0,0] ![5,2,4,7,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1896,valid1897⟩
def node1899 : Tree := (.bad r212)
theorem valid1899 : node1899.valid ![0,2,4,2,0,4,0] ![5,2,4,7,5,4,2]=true := by decide +kernel
def node1900 : Tree := .branch 5 4 node1898 node1899
theorem valid1900 : node1900.valid ![0,2,4,2,0,0,0] ![5,2,4,7,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1898,valid1899⟩
def node1901 : Tree := (.bad r513)
theorem valid1901 : node1901.valid ![0,2,4,2,0,0,3] ![5,2,4,7,5,4,3]=true := by decide +kernel
def node1902 : Tree := .branch 6 3 node1900 node1901
theorem valid1902 : node1902.valid ![0,2,4,2,0,0,0] ![5,2,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1900,valid1901⟩
def node1903 : Tree := .branch 3 2 node1883 node1902
theorem valid1903 : node1903.valid ![0,2,4,1,0,0,0] ![5,2,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1883,valid1902⟩
def node1904 : Tree := .branch 3 1 node1876 node1903
theorem valid1904 : node1904.valid ![0,2,4,0,0,0,0] ![5,2,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1876,valid1903⟩
def node1905 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 5 3 (.branch 6 3 .skip (.bad r95)) (.bad r133))) (.bad r169)))) (.branch 5 4 (.branch 4 2 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r134))) (.bad r170))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r507))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.branch 4 5 (.branch 5 2 .skip (.bad r205)) (.bad r387)))) (.branch 5 1 (.branch 4 5 .skip (.bad r206)) (.bad r629))) (.bad r508))) (.bad r171)) (.bad r628))) (.bad r506)))
theorem valid1905 : node1905.valid ![0,3,4,0,0,0,0] ![0,3,4,0,5,4,3]=true := by decide +kernel
def node1906 : Tree := (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 5 4 (.branch 6 2 .skip (.branch 0 2 (.branch 5 3 .skip (.bad r133)) (.bad r2178))) (.bad r169))) (.bad r627))))
theorem valid1906 : node1906.valid ![1,3,4,0,0,0,0] ![5,3,4,0,0,4,3]=true := by decide +kernel
def node1907 : Tree := (.branch 5 4 (.branch 0 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r134)) (.bad r170))) (.bad r203)))) (.branch 5 3 (.branch 6 3 (.branch 4 3 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r204))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r387))) (.bad r1570))) (.bad r508)) (.bad r1569))) (.bad r171)) (.bad r628))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r507)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 .skip (.branch 6 1 (.branch 4 5 .skip (.branch 5 1 .skip (.bad r387))) (.bad r1570))) (.bad r508)) (.bad r1569))) (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r507)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r1570))) (.branch 6 1 (.branch 4 4 .skip (.branch 0 4 (.branch 4 5 .skip (.bad r387)) (.bad r3136))) (.bad r629))) (.bad r508)) (.bad r1569)))) (.bad r628))) (.bad r2179))) (.bad r506))
theorem valid1907 : node1907.valid ![1,3,4,0,1,0,0] ![5,3,4,0,5,4,3]=true := by decide +kernel
def node1908 : Tree := .branch 4 1 node1906 node1907
theorem valid1908 : node1908.valid ![1,3,4,0,0,0,0] ![5,3,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1906,valid1907⟩
def node1909 : Tree := .branch 0 1 node1905 node1908
theorem valid1909 : node1909.valid ![0,3,4,0,0,0,0] ![5,3,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1905,valid1908⟩
def node1910 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r175))) (.bad r207))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r631))) (.branch 6 2 (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r177))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r389))) (.branch 4 4 (.branch 6 1 .skip (.bad r210)) (.bad r512))) (.bad r388))) (.bad r209)) (.bad r632))) (.bad r208)))
theorem valid1910 : node1910.valid ![0,3,4,1,0,0,0] ![0,3,4,1,5,3,3]=true := by decide +kernel
def node1911 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r175))) (.bad r207))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r631))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r388)) (.bad r512)))) (.branch 5 1 (.branch 4 4 .skip (.bad r389)) (.bad r1572))) (.bad r632))) (.bad r208)) (.bad r1571)))
theorem valid1911 : node1911.valid ![1,3,4,1,0,0,0] ![1,3,4,1,4,3,3]=true := by decide +kernel
def node1912 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r175)) (.bad r207))) (.bad r510)))) (.branch 5 3 (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 2 .skip (.branch 5 1 .skip (.bad r511))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r388)) (.bad r512)))) (.branch 5 1 (.branch 4 4 .skip (.bad r389)) (.bad r1572))) (.bad r632))) (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r511)) (.bad r631)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r388)) (.bad r3139))) (.bad r512))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r389)) (.bad r3140))) (.bad r1572))) (.bad r632)))) (.bad r208)) (.bad r1571)))
theorem valid1912 : node1912.valid ![2,3,4,1,0,0,0] ![5,3,4,1,4,3,3]=true := by decide +kernel
def node1913 : Tree := .branch 0 2 node1911 node1912
theorem valid1913 : node1913.valid ![1,3,4,1,0,0,0] ![5,3,4,1,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1911,valid1912⟩
def node1914 : Tree := (.bad r1525)
theorem valid1914 : node1914.valid ![1,3,4,1,5,0,0] ![5,3,4,1,5,3,3]=true := by decide +kernel
def node1915 : Tree := .branch 4 5 node1913 node1914
theorem valid1915 : node1915.valid ![1,3,4,1,0,0,0] ![5,3,4,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1913,valid1914⟩
def node1916 : Tree := .branch 0 1 node1910 node1915
theorem valid1916 : node1916.valid ![0,3,4,1,0,0,0] ![5,3,4,1,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1910,valid1915⟩
def node1917 : Tree := (.branch 3 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r145)) (.bad r180)))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r181)) (.bad r213)))) (.branch 5 2 (.branch 6 1 .skip (.branch 4 3 (.branch 5 1 (.branch 6 2 .skip (.bad r214)) (.bad r391)) (.bad r515))) (.bad r514))) (.bad r390))) (.branch 5 3 (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r392)))) (.branch 6 2 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r635))) (.branch 5 1 (.branch 4 3 .skip (.bad r219)) (.bad r517))) (.bad r393))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r395))) (.bad r637))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r626))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r520))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r505)) (.bad r397)) (.bad r625))) (.bad r519))) (.bad r624)) (.bad r518)) (.bad r636))) (.bad r516)))
theorem valid1917 : node1917.valid ![0,3,4,2,0,0,0] ![0,3,4,7,3,3,2]=true := by decide +kernel
def node1918 : Tree := (.branch 0 2 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1573))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 5 2 .skip (.branch 4 2 .skip (.bad r514))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r213)) (.bad r391))) (.bad r515))) (.bad r390)) (.bad r1574))) (.branch 0 3 (.branch 4 1 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r1573))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r514)) (.bad r1526)))) (.branch 4 3 (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r213)) (.bad r391))) (.bad r515))) (.bad r390)) (.bad r1574))) (.branch 4 1 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 3 .skip (.bad r3142))) (.bad r1573))) (.bad r633))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r514)) (.bad r1526)))) (.branch 4 3 (.branch 5 1 .skip (.branch 0 4 (.branch 4 2 (.branch 5 2 .skip (.bad r213)) (.bad r391)) (.bad r3143))) (.bad r515))) (.bad r390)) (.bad r1574)))))
theorem valid1918 : node1918.valid ![1,3,4,2,0,0,0] ![5,3,4,2,3,3,2]=true := by decide +kernel
def node1919 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r392)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 3 .skip (.branch 6 1 .skip (.bad r219))) (.branch 4 2 (.branch 6 1 .skip (.bad r517)) (.bad r635))) (.bad r393)) (.bad r1527))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 3 5 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r395))) (.bad r637))) (.branch 4 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 .skip (.branch 3 6 .skip (.bad r626))) (.branch 3 6 (.branch 6 1 .skip (.bad r226)) (.bad r520))) (.branch 5 1 (.branch 6 1 (.branch 3 7 .skip (.bad r505)) (.bad r397)) (.bad r625))) (.bad r519))) (.bad r624)) (.bad r518)) (.bad r636)))
theorem valid1919 : node1919.valid ![1,3,4,3,0,0,0] ![1,3,4,7,3,2,2]=true := by decide +kernel
def node1920 : Tree := (.branch 3 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r392)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1528))) (.branch 4 2 (.branch 6 1 .skip (.bad r517)) (.bad r635))) (.bad r393)) (.bad r1527))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 (.branch 6 1 (.branch 3 5 .skip (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.bad r519)) (.bad r2180)))) (.branch 4 1 (.branch 3 6 .skip (.bad r626)) (.bad r637))) (.branch 6 1 (.branch 3 6 (.branch 4 1 .skip (.branch 3 5 (.branch 4 2 .skip (.bad r395)) (.bad r625))) (.bad r520)) (.bad r1529))) (.bad r624)) (.bad r518)) (.bad r636)))
theorem valid1920 : node1920.valid ![2,3,4,3,0,0,0] ![2,3,4,6,3,2,2]=true := by decide +kernel
def node1921 : Tree := (.branch 4 3 (.branch 3 4 (.branch 0 4 (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r217)) (.bad r392)))) (.branch 5 2 (.branch 6 2 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r517))) (.branch 5 1 (.branch 6 1 .skip (.bad r1528)) (.bad r635))) (.bad r393)) (.bad r1527))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 1 .skip (.branch 5 1 .skip (.branch 4 2 (.branch 5 2 .skip (.bad r1527)) (.bad r635)))) (.branch 5 1 (.branch 4 2 .skip (.bad r1528)) (.bad r3147))) (.branch 5 2 (.branch 4 1 .skip (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.bad r635))) (.bad r3888))) (.bad r3887))) (.bad r3146))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 1 .skip (.branch 3 6 (.branch 4 2 .skip (.branch 0 4 (.branch 3 5 .skip (.bad r519)) (.bad r3148))) (.bad r2180))) (.branch 3 5 (.branch 4 1 .skip (.bad r637)) (.bad r2644))) (.branch 4 1 (.branch 6 1 (.branch 3 5 .skip (.branch 0 4 (.branch 3 6 .skip (.bad r520)) (.bad r3149))) (.bad r1529)) (.bad r2643))) (.bad r518)) (.bad r636))) (.bad r2642))
theorem valid1921 : node1921.valid ![3,3,4,3,0,0,0] ![5,3,4,6,3,2,2]=true := by decide +kernel
def node1922 : Tree := .branch 0 3 node1920 node1921
theorem valid1922 : node1922.valid ![2,3,4,3,0,0,0] ![5,3,4,6,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1920,valid1921⟩
def node1923 : Tree := (.bad r2181)
theorem valid1923 : node1923.valid ![2,3,4,7,0,0,0] ![5,3,4,7,3,2,2]=true := by decide +kernel
def node1924 : Tree := .branch 3 7 node1922 node1923
theorem valid1924 : node1924.valid ![2,3,4,3,0,0,0] ![5,3,4,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1922,valid1923⟩
def node1925 : Tree := .branch 0 2 node1919 node1924
theorem valid1925 : node1925.valid ![1,3,4,3,0,0,0] ![5,3,4,7,3,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1919,valid1924⟩
def node1926 : Tree := (.bad r516)
theorem valid1926 : node1926.valid ![1,3,4,3,0,3,0] ![5,3,4,7,3,3,2]=true := by decide +kernel
def node1927 : Tree := .branch 5 3 node1925 node1926
theorem valid1927 : node1927.valid ![1,3,4,3,0,0,0] ![5,3,4,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1925,valid1926⟩
def node1928 : Tree := .branch 3 3 node1918 node1927
theorem valid1928 : node1928.valid ![1,3,4,2,0,0,0] ![5,3,4,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1918,valid1927⟩
def node1929 : Tree := .branch 0 1 node1917 node1928
theorem valid1929 : node1929.valid ![0,3,4,2,0,0,0] ![5,3,4,7,3,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1917,valid1928⟩
def node1930 : Tree := (.bad r634)
theorem valid1930 : node1930.valid ![0,3,4,2,4,0,0] ![5,3,4,7,4,3,2]=true := by decide +kernel
def node1931 : Tree := .branch 4 4 node1929 node1930
theorem valid1931 : node1931.valid ![0,3,4,2,0,0,0] ![5,3,4,7,4,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1929,valid1930⟩
def node1932 : Tree := (.bad r216)
theorem valid1932 : node1932.valid ![0,3,4,2,5,0,0] ![5,3,4,7,5,3,2]=true := by decide +kernel
def node1933 : Tree := .branch 4 5 node1931 node1932
theorem valid1933 : node1933.valid ![0,3,4,2,0,0,0] ![5,3,4,7,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1931,valid1932⟩
def node1934 : Tree := (.bad r513)
theorem valid1934 : node1934.valid ![0,3,4,2,0,0,3] ![5,3,4,7,5,3,3]=true := by decide +kernel
def node1935 : Tree := .branch 6 3 node1933 node1934
theorem valid1935 : node1935.valid ![0,3,4,2,0,0,0] ![5,3,4,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1933,valid1934⟩
def node1936 : Tree := .branch 3 2 node1916 node1935
theorem valid1936 : node1936.valid ![0,3,4,1,0,0,0] ![5,3,4,7,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1916,valid1935⟩
def node1937 : Tree := (.bad r630)
theorem valid1937 : node1937.valid ![0,3,4,1,0,4,0] ![5,3,4,7,5,4,3]=true := by decide +kernel
def node1938 : Tree := .branch 5 4 node1936 node1937
theorem valid1938 : node1938.valid ![0,3,4,1,0,0,0] ![5,3,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1936,valid1937⟩
def node1939 : Tree := .branch 3 1 node1909 node1938
theorem valid1939 : node1939.valid ![0,3,4,0,0,0,0] ![5,3,4,7,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1909,valid1938⟩
def node1940 : Tree := (.branch 4 1 (.branch 5 2 .skip (.branch 6 2 (.branch 5 4 .skip (.branch 6 1 .skip (.bad r169))) (.bad r745))) (.branch 6 3 (.branch 5 4 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r507)))) (.branch 6 2 (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r747))) (.branch 5 1 (.branch 4 5 .skip (.bad r206)) (.bad r629))) (.bad r508))) (.bad r628))) (.bad r506)) (.bad r746)))
theorem valid1940 : node1940.valid ![0,4,4,0,0,0,0] ![0,4,4,0,5,4,3]=true := by decide +kernel
def node1941 : Tree := (.branch 5 1 .skip (.branch 6 3 (.branch 5 2 .skip (.branch 6 2 (.branch 5 3 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 5 4 .skip (.bad r3262))) (.bad r1620))) (.bad r745))) (.bad r627)))
theorem valid1941 : node1941.valid ![1,4,4,0,0,0,0] ![5,4,4,0,0,4,3]=true := by decide +kernel
def node1942 : Tree := (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r170)) (.bad r203)))) (.branch 5 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r507)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 5 .skip (.branch 6 1 .skip (.bad r206))) (.branch 4 4 (.branch 6 1 .skip (.bad r629)) (.bad r747))) (.bad r508)) (.bad r1569))) (.bad r628)))
theorem valid1942 : node1942.valid ![1,4,4,0,1,0,0] ![1,4,4,0,5,3,2]=true := by decide +kernel
def node1943 : Tree := (.branch 4 2 (.branch 6 1 .skip (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 0 4 (.branch 5 3 .skip (.bad r203)) (.bad r3263))) (.bad r1621)))) (.branch 5 3 (.branch 0 3 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r507)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r1570))) (.branch 4 4 (.branch 6 1 .skip (.bad r629)) (.bad r747))) (.bad r508)) (.bad r1569))) (.branch 4 5 (.branch 0 4 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r204)) (.bad r507)))) (.branch 5 2 (.branch 6 2 (.branch 4 4 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r629))) (.branch 5 1 (.branch 6 1 .skip (.bad r1570)) (.bad r747))) (.bad r508)) (.bad r1569))) (.branch 6 2 (.branch 0 5 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r1569)) (.bad r747)))) (.branch 5 1 (.branch 4 4 .skip (.bad r1570)) (.bad r3266))) (.branch 5 2 (.branch 4 3 .skip (.branch 6 1 (.branch 4 4 .skip (.branch 5 1 .skip (.bad r747))) (.bad r3956))) (.bad r3955))) (.bad r3265))) (.bad r2682))) (.bad r628)))
theorem valid1943 : node1943.valid ![2,4,4,0,1,0,0] ![5,4,4,0,5,3,2]=true := by decide +kernel
def node1944 : Tree := .branch 0 2 node1942 node1943
theorem valid1944 : node1944.valid ![1,4,4,0,1,0,0] ![5,4,4,0,5,3,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1942,valid1943⟩
def node1945 : Tree := (.bad r506)
theorem valid1945 : node1945.valid ![1,4,4,0,1,4,0] ![5,4,4,0,5,4,2]=true := by decide +kernel
def node1946 : Tree := .branch 5 4 node1944 node1945
theorem valid1946 : node1946.valid ![1,4,4,0,1,0,0] ![5,4,4,0,5,4,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1944,valid1945⟩
def node1947 : Tree := (.bad r746)
theorem valid1947 : node1947.valid ![1,4,4,0,1,0,3] ![5,4,4,0,5,4,3]=true := by decide +kernel
def node1948 : Tree := .branch 6 3 node1946 node1947
theorem valid1948 : node1948.valid ![1,4,4,0,1,0,0] ![5,4,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1946,valid1947⟩
def node1949 : Tree := .branch 4 1 node1941 node1948
theorem valid1949 : node1949.valid ![1,4,4,0,0,0,0] ![5,4,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1941,valid1948⟩
def node1950 : Tree := .branch 0 1 node1940 node1949
theorem valid1950 : node1950.valid ![0,4,4,0,0,0,0] ![5,4,4,0,5,4,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1940,valid1949⟩
def node1951 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r627))) (.bad r745))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r857))) (.branch 6 2 (.branch 5 3 (.branch 4 3 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r507))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 4 .skip (.bad r849))) (.branch 4 4 (.branch 6 1 .skip (.bad r629)) (.bad r747))) (.bad r848))) (.bad r628)) (.bad r858))) (.bad r746)))
theorem valid1951 : node1951.valid ![0,5,4,0,0,0,0] ![0,5,4,0,5,3,3]=true := by decide +kernel
def node1952 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r627)) (.bad r745))) (.bad r956)))) (.branch 6 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r957))) (.bad r857))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r848)) (.bad r747)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r507)) (.bad r629))) (.bad r849))) (.bad r628)) (.bad r858))) (.bad r746)))
theorem valid1952 : node1952.valid ![0,6,4,0,0,0,0] ![0,6,4,0,4,3,3]=true := by decide +kernel
def node1953 : Tree := (.branch 1 8 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r627)) (.bad r745))) (.bad r956)))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 9 .skip (.bad r1337))) (.branch 1 9 (.branch 6 1 .skip (.bad r956)) (.bad r1338)))) (.bad r1211))) (.bad r1210)))
theorem valid1953 : node1953.valid ![0,7,4,0,0,0,0] ![0,10,4,0,0,3,3]=true := by decide +kernel
def node1954 : Tree := (.branch 5 3 (.branch 6 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r849))) (.branch 6 1 (.branch 4 4 .skip (.bad r747)) (.bad r1092))) (.bad r858)) (.bad r1093))) (.branch 4 4 (.branch 1 9 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1092))) (.branch 5 1 (.branch 6 1 .skip (.bad r1094)) (.bad r1212))) (.bad r858)) (.bad r1093))) (.branch 6 2 (.branch 1 10 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1093)) (.bad r1212)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1094)) (.bad r1340))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1434))) (.branch 4 2 (.branch 6 1 .skip (.bad r1340)) (.bad r1435))) (.bad r1433))) (.bad r1339))) (.bad r1213))) (.bad r746)) (.bad r1091))
theorem valid1954 : node1954.valid ![0,7,4,0,1,0,0] ![0,10,4,0,4,3,3]=true := by decide +kernel
def node1955 : Tree := .branch 4 1 node1953 node1954
theorem valid1955 : node1955.valid ![0,7,4,0,0,0,0] ![0,10,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1953,valid1954⟩
def node1956 : Tree := .branch 1 7 node1952 node1955
theorem valid1956 : node1956.valid ![0,6,4,0,0,0,0] ![0,10,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1952,valid1955⟩
def node1957 : Tree := (.bad r968)
theorem valid1957 : node1957.valid ![0,6,4,0,5,0,0] ![0,10,4,0,5,3,3]=true := by decide +kernel
def node1958 : Tree := .branch 4 5 node1956 node1957
theorem valid1958 : node1958.valid ![0,6,4,0,0,0,0] ![0,10,4,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1956,valid1957⟩
def node1959 : Tree := .branch 1 6 node1951 node1958
theorem valid1959 : node1959.valid ![0,5,4,0,0,0,0] ![0,10,4,0,5,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1951,valid1958⟩
def node1960 : Tree := (.branch 4 1 (.branch 6 2 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 3 .skip (.bad r627))) (.bad r745))) (.branch 6 3 (.branch 4 2 (.branch 5 2 .skip (.branch 6 1 .skip (.bad r857))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r848)) (.bad r747)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r507)) (.bad r629))) (.bad r849))) (.bad r628)) (.bad r858))) (.bad r746)))
theorem valid1960 : node1960.valid ![1,5,4,0,0,0,0] ![1,5,4,0,4,3,3]=true := by decide +kernel
def node1961 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r627)) (.bad r745))) (.bad r1620)))) (.branch 6 3 (.branch 0 3 (.branch 4 2 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 .skip (.branch 6 2 .skip (.bad r1621))) (.bad r857))) (.branch 6 2 (.branch 5 3 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r848)) (.bad r747)))) (.branch 4 4 (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r507)) (.bad r629))) (.bad r849))) (.bad r628)) (.bad r858))) (.branch 5 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r1621)) (.bad r857)))) (.branch 6 2 (.branch 6 1 (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.branch 0 4 (.branch 4 3 .skip (.bad r848)) (.bad r3386))) (.bad r747))) (.branch 5 1 (.branch 4 3 .skip (.branch 0 4 (.branch 4 4 .skip (.bad r849)) (.bad r3387))) (.bad r2727))) (.bad r858))) (.bad r2726))) (.bad r746)))
theorem valid1961 : node1961.valid ![2,5,4,0,0,0,0] ![5,5,4,0,4,3,3]=true := by decide +kernel
def node1962 : Tree := .branch 0 2 node1960 node1961
theorem valid1962 : node1962.valid ![1,5,4,0,0,0,0] ![5,5,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1960,valid1961⟩
def node1963 : Tree := (.branch 4 1 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r627)) (.bad r745))) (.bad r956)))) (.branch 5 3 (.branch 6 3 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r857)))) (.branch 6 2 (.branch 6 1 (.branch 4 3 .skip (.branch 5 1 .skip (.branch 4 4 (.branch 5 2 .skip (.bad r848)) (.bad r747)))) (.branch 5 1 (.branch 4 4 .skip (.bad r849)) (.bad r1762))) (.bad r858))) (.bad r746)) (.bad r1761)))
theorem valid1963 : node1963.valid ![1,6,4,0,0,0,0] ![1,6,4,0,4,3,3]=true := by decide +kernel
def node1964 : Tree := (.branch 6 3 (.branch 4 1 (.branch 5 1 .skip (.branch 1 8 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r745)) (.bad r956)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 5 3 .skip (.branch 1 9 .skip (.bad r1338))) (.bad r1904))) (.bad r1211)))) (.branch 5 3 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 3 .skip (.bad r1094))) (.branch 4 3 (.branch 6 1 .skip (.bad r1092)) (.bad r1837))) (.bad r858)) (.bad r1093))) (.branch 6 2 (.branch 4 4 (.branch 6 1 (.branch 5 1 .skip (.branch 4 3 (.branch 4 2 (.branch 1 10 .skip (.branch 5 2 .skip (.bad r1433))) (.branch 5 2 (.branch 1 10 .skip (.bad r1435)) (.bad r1093))) (.bad r1212))) (.branch 4 3 (.branch 5 2 (.branch 4 2 (.branch 5 1 .skip (.branch 1 9 .skip (.bad r1340))) (.branch 1 9 (.branch 5 1 .skip (.bad r1092)) (.bad r1955))) (.bad r857)) (.bad r1094))) (.bad r1213)) (.bad r1905))) (.bad r1091))) (.bad r1836))
theorem valid1964 : node1964.valid ![1,7,4,0,0,0,0] ![1,10,4,0,4,3,3]=true := by decide +kernel
def node1965 : Tree := .branch 1 7 node1963 node1964
theorem valid1965 : node1965.valid ![1,6,4,0,0,0,0] ![1,10,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1963,valid1964⟩
def node1966 : Tree := (.branch 0 3 (.branch 1 7 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.branch 5 2 (.branch 6 3 .skip (.bad r627)) (.bad r745))) (.bad r956)))) (.branch 6 3 (.branch 5 1 .skip (.branch 6 2 (.branch 5 2 .skip (.branch 5 3 (.branch 6 1 .skip (.branch 1 8 .skip (.bad r1904))) (.branch 1 8 (.branch 6 1 .skip (.bad r956)) (.bad r2432)))) (.bad r2386))) (.bad r1836))) (.branch 1 9 (.branch 6 3 (.branch 5 1 .skip (.branch 0 4 (.branch 1 7 (.branch 5 2 .skip (.branch 6 1 .skip (.branch 5 3 (.branch 6 2 .skip (.bad r745)) (.bad r956)))) (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 1 8 .skip (.branch 5 3 .skip (.bad r2432))) (.bad r2838))) (.bad r2386))) (.branch 1 8 (.branch 6 2 (.branch 5 2 .skip (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r3498))) (.bad r3497)) .skip))) (.bad r2779)) .skip))
theorem valid1966 : node1966.valid ![2,6,4,0,0,0,0] ![5,9,4,0,0,3,3]=true := by decide +kernel
def node1967 : Tree := (.branch 1 7 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 4 4 .skip (.branch 6 1 .skip (.bad r849))) (.branch 6 1 (.branch 4 4 .skip (.bad r747)) (.bad r1762))) (.bad r858)) (.bad r2342))) (.branch 4 4 (.branch 1 8 (.branch 4 2 (.branch 5 1 .skip (.branch 6 1 .skip (.branch 5 2 (.branch 6 2 .skip (.bad r957)) (.bad r857)))) (.branch 5 2 (.branch 6 2 (.branch 4 3 (.branch 5 1 .skip (.branch 6 1 .skip (.bad r1092))) (.branch 5 1 (.branch 6 1 .skip (.bad r1094)) (.bad r1837))) (.bad r858)) (.bad r1093))) (.branch 6 2 (.branch 1 9 (.branch 6 1 (.branch 4 2 .skip (.branch 5 1 .skip (.branch 4 3 (.branch 5 2 .skip (.bad r1093)) (.bad r1212)))) (.branch 5 1 (.branch 4 3 .skip (.bad r1094)) (.bad r2433))) (.branch 5 2 (.branch 5 1 (.branch 6 1 .skip (.branch 4 2 .skip (.bad r1955))) (.branch 4 2 (.branch 6 1 .skip (.bad r1340)) (.bad r2477))) (.bad r1954))) (.bad r1905))) (.bad r2387)))
theorem valid1967 : node1967.valid ![2,6,4,0,1,0,0] ![2,9,4,0,4,2,2]=true := by decide +kernel
def node1968 : Tree := (.branch 1 9 (.branch 4 2 (.branch 0 4 (.branch 6 1 .skip (.branch 5 2 (.branch 5 1 (.branch 1 8 .skip (.branch 6 2 .skip (.bad r1905))) (.branch 6 2 (.branch 1 8 .skip (.bad r2433)) (.bad r957))) (.bad r857))) (.branch 1 8 (.branch 6 1 .skip (.branch 6 2 (.branch 5 1 .skip (.branch 1 7 (.branch 5 2 .skip (.bad r857)) (.bad r3582))) (.bad r3499))) .skip)) (.branch 5 2 (.branch 6 2 (.branch 5 1 (.branch 6 1 (.branch 4 4 .skip (.branch 0 4 (.branch 1 7 .skip (.bad r2387)) (.bad r3500))) (.branch 4 3 (.branch 1 8 .skip (.bad r2891)) (.bad r2343))) (.branch 4 3 (.branch 6 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad r1762)) (.bad r2780))) (.bad r858)) (.bad r2342))) .skip)
theorem valid1968 : node1968.valid ![3,6,4,0,1,0,0] ![5,9,4,0,4,2,2]=true := by decide +kernel
def node1969 : Tree := .branch 0 3 node1967 node1968
theorem valid1969 : node1969.valid ![2,6,4,0,1,0,0] ![5,9,4,0,4,2,2]=true := Bool.and_eq_true_iff.mpr ⟨valid1967,valid1968⟩
def node1970 : Tree := (.bad r746)
theorem valid1970 : node1970.valid ![2,6,4,0,1,0,3] ![5,9,4,0,4,2,3]=true := by decide +kernel
def node1971 : Tree := .branch 6 3 node1969 node1970
theorem valid1971 : node1971.valid ![2,6,4,0,1,0,0] ![5,9,4,0,4,2,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1969,valid1970⟩
def node1972 : Tree := (.bad r1761)
theorem valid1972 : node1972.valid ![2,6,4,0,1,3,0] ![5,9,4,0,4,3,3]=true := by decide +kernel
def node1973 : Tree := .branch 5 3 node1971 node1972
theorem valid1973 : node1973.valid ![2,6,4,0,1,0,0] ![5,9,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1971,valid1972⟩
def node1974 : Tree := .branch 4 1 node1966 node1973
theorem valid1974 : node1974.valid ![2,6,4,0,0,0,0] ![5,9,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1966,valid1973⟩
def node1975 : Tree := .skip
theorem valid1975 : node1975.valid ![2,10,4,0,0,0,0] ![5,10,4,0,4,3,3]=true := by decide +kernel
def node1976 : Tree := .branch 1 10 node1974 node1975
theorem valid1976 : node1976.valid ![2,6,4,0,0,0,0] ![5,10,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1974,valid1975⟩
def node1977 : Tree := .branch 0 2 node1965 node1976
theorem valid1977 : node1977.valid ![1,6,4,0,0,0,0] ![5,10,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1965,valid1976⟩
def node1978 : Tree := .branch 1 6 node1962 node1977
theorem valid1978 : node1978.valid ![1,5,4,0,0,0,0] ![5,10,4,0,4,3,3]=true := Bool.and_eq_true_iff.mpr ⟨valid1962,valid1977⟩
def node1979 : Tree := (.bad r1677)
theorem valid1979 : node1979.valid ![1,5,4,0,5,0,0] ![5,10,4,0,5,3,3]=true := by decide +kernel

end
end Profile60
