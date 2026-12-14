module

public import UnitDistance.MixedTower.Base.Sieve.Checks

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

/-!
# Complete signed label certificates for norms below 4000
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Checks
open UnitDistance.MixedTower.Sieve

def Split (p : ℕ) : Prop :=
  ∃ i r u v : ZMod p, Frame i r u v ∧ ∃ labels, Signed p i r u v labels

def Strong (p : ℕ) : Prop :=
  ∃ t, ∃ i r u v : Q p t, Frame i r u v ∧ ∃ labels, Signed (p^2) i r u v labels

def splitPrimes : List ℕ := [113,137,173,197,229,241,257,293,421,593,709,797,953,1009,1013,1021,1069,1097,1193,1217,1249,1277,1381,1429,1433,1493,1669,1697,1741,1861,1973,2029,2089,2161,2213,2221,2269,2281,2341,2357,2417,2633,2749,2753,2777,2837,2897,2957,3049,3109,3181,3257,3301,3361,3469,3533,3557,3677,3709,3769,3889,3917]

theorem split_table (p : ℕ) (hp : p ∈ splitPrimes) : Split p := by
  simp only [splitPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨15,44,11,67,by constructor <;> decide +kernel,
      table 1137 710 834 1781 1330 1765 673 1142,by decide +kernel⟩
  · exact ⟨37,17,48,65,by constructor <;> decide +kernel,
      table 645 338 193 1558 1702 17 290 1173,by decide +kernel⟩
  · exact ⟨80,19,10,110,by constructor <;> decide +kernel,
      table 377 1145 1710 942 41 809 1182 1950,by decide +kernel⟩
  · exact ⟨14,58,97,149,by constructor <;> decide +kernel,
      table 1370 1338 762 1178 1034 618 938 970,by decide +kernel⟩
  · exact ⟨107,106,114,190,by constructor <;> decide +kernel,
      table 139 92 120 1455 152 815 1739 1660,by decide +kernel⟩
  · exact ⟨64,16,113,217,by constructor <;> decide +kernel,
      table 532 276 419 675 2004 724 1795 515,by decide +kernel⟩
  · exact ⟨16,23,8,138,by constructor <;> decide +kernel,
      table 97 182 402 1093 386 565 1745 1638,by decide +kernel⟩
  · exact ⟨138,111,61,249,by constructor <;> decide +kernel,
      table 877 1389 1805 269 2045 509 925 1437,by decide +kernel⟩
  · exact ⟨29,65,180,277,by constructor <;> decide +kernel,
      table 1512 63 972 795 859 1004 191 776,by decide +kernel⟩
  · exact ⟨77,269,191,434,by constructor <;> decide +kernel,
      table 769 982 1266 293 738 341 945 774,by decide +kernel⟩
  · exact ⟨96,208,271,310,by constructor <;> decide +kernel,
      table 619 1244 1112 495 728 271 1099 668,by decide +kernel⟩
  · exact ⟨215,183,38,65,by constructor <;> decide +kernel,
      table 190 990 1193 457 1070 1870 857 1593,by decide +kernel⟩
  · exact ⟨442,341,418,530,by constructor <;> decide +kernel,
      table 1030 1201 1621 1506 1573 1010 1238 1025,by decide +kernel⟩
  · exact ⟨469,32,140,927,by constructor <;> decide +kernel,
      table 1476 1700 1747 947 164 964 211 1459,by decide +kernel⟩
  · exact ⟨45,415,367,448,by constructor <;> decide +kernel,
      table 1838 1102 1337 89 1470 1758 1225 425,by decide +kernel⟩
  · exact ⟨374,329,84,821,by constructor <;> decide +kernel,
      table 792 1743 1340 1515 1451 1308 1615 1528,by decide +kernel⟩
  · exact ⟨249,420,371,886,by constructor <;> decide +kernel,
      table 443 1900 1832 1279 1960 543 411 1836,by decide +kernel⟩
  · exact ⟨341,47,504,337,by constructor <;> decide +kernel,
      table 998 1329 1909 1186 1893 722 1366 993,by decide +kernel⟩
  · exact ⟨186,49,197,1029,by constructor <;> decide +kernel,
      table 626 453 1430 1313 1425 1350 437 1122,by decide +kernel⟩
  · exact ⟨78,254,293,315,by constructor <;> decide +kernel,
      table 226 853 262 433 1793 2006 1317 242,by decide +kernel⟩
  · exact ⟨585,162,236,305,by constructor <;> decide +kernel,
      table 1860 580 1171 403 1156 1924 563 307,by decide +kernel⟩
  · exact ⟨113,80,491,1223,by constructor <;> decide +kernel,
      table 74 1610 298 1834 442 1978 1754 218,by decide +kernel⟩
  · exact ⟨366,388,284,547,by constructor <;> decide +kernel,
      table 1352 1695 780 1499 1019 1356 1663 968,by decide +kernel⟩
  · exact ⟨620,38,406,1230,by constructor <;> decide +kernel,
      table 1471 1544 1627 1772 204 27 1768 831,by decide +kernel⟩
  · exact ⟨542,674,49,1134,by constructor <;> decide +kernel,
      table 390 1873 789 194 1285 178 310 1921,by decide +kernel⟩
  · exact ⟨432,222,565,1080,by constructor <;> decide +kernel,
      table 1802 362 202 170 90 58 410 2042,by decide +kernel⟩
  · exact ⟨220,286,361,1540,by constructor <;> decide +kernel,
      table 280 1231 1852 2027 427 284 591 504,by decide +kernel⟩
  · exact ⟨414,267,57,1352,by constructor <;> decide +kernel,
      table 230 1585 1141 1954 613 2002 86 1761,by decide +kernel⟩
  · exact ⟨59,339,711,437,by constructor <;> decide +kernel,
      table 1560 975 60 235 1707 1564 1359 1784,by decide +kernel⟩
  · exact ⟨61,302,569,156,by constructor <;> decide +kernel,
      table 79 1016 939 796 828 1003 1304 207,by decide +kernel⟩
  · exact ⟨259,691,321,1857,by constructor <;> decide +kernel,
      table 649 1929 1374 94 1497 1753 366 622,by decide +kernel⟩
  · exact ⟨992,559,691,540,by constructor <;> decide +kernel,
      table 604 651 1967 632 1839 1176 636 715,by decide +kernel⟩
  · exact ⟨789,648,816,2064,by constructor <;> decide +kernel,
      table 787 115 1284 100 1299 1651 1636 772,by decide +kernel⟩
  · exact ⟨147,528,546,94,by constructor <;> decide +kernel,
      table 116 884 1475 1731 1460 180 867 1635,by decide +kernel⟩
  · exact ⟨1083,194,509,2147,by constructor <;> decide +kernel,
      table 777 105 1054 382 1273 1945 1678 1006,by decide +kernel⟩
  · exact ⟨790,216,1054,1160,by constructor <;> decide +kernel,
      table 187 1644 1576 1535 1704 799 155 1580,by decide +kernel⟩
  · exact ⟨982,387,1062,1112,by constructor <;> decide +kernel,
      table 1064 2047 1132 699 1179 556 1823 680,by decide +kernel⟩
  · exact ⟨710,1031,574,1672,by constructor <;> decide +kernel,
      table 1063 1063 295 295 327 327 583 583,by decide +kernel⟩
  · exact ⟨153,1146,777,1852,by constructor <;> decide +kernel,
      table 315 396 1896 1247 1928 607 1915 1964,by decide +kernel⟩
  · exact ⟨633,1039,987,251,by constructor <;> decide +kernel,
      table 654 2030 249 921 1566 894 265 617,by decide +kernel⟩
  · exact ⟨592,110,473,1481,by constructor <;> decide +kernel,
      table 1042 1957 1526 1345 1521 1318 2005 514,by decide +kernel⟩
  · exact ⟨1224,1259,980,1719,by constructor <;> decide +kernel,
      table 549 2034 1 214 1542 1713 2018 1109,by decide +kernel⟩
  · exact ⟨640,1348,745,190,by constructor <;> decide +kernel,
      table 76 1787 895 1736 1439 1608 12 1755,by decide +kernel⟩
  · exact ⟨794,382,814,2031,by constructor <;> decide +kernel,
      table 1749 770 1265 1062 1270 1089 1298 1701,by decide +kernel⟩
  · exact ⟨190,540,426,1231,by constructor <;> decide +kernel,
      table 934 1297 405 1058 389 594 1302 961,by decide +kernel⟩
  · exact ⟨416,306,1318,1366,by constructor <;> decide +kernel,
      table 1658 1658 378 378 394 394 1674 1674,by decide +kernel⟩
  · exact ⟨1120,940,1168,2466,by constructor <;> decide +kernel,
      table 933 18 321 502 1830 2033 2 1493,by decide +kernel⟩
  · exact ⟨1222,77,843,1766,by constructor <;> decide +kernel,
      table 490 490 234 234 26 26 282 282,by decide +kernel⟩
  · exact ⟨475,958,441,1457,by constructor <;> decide +kernel,
      table 1636 772 1299 1651 1284 100 787 115,by decide +kernel⟩
  · exact ⟨727,453,235,2061,by constructor <;> decide +kernel,
      table 1356 1019 1663 968 1695 1352 780 1499,by decide +kernel⟩
  · exact ⟨282,520,610,304,by constructor <;> decide +kernel,
      table 319 1256 539 716 748 603 520 447,by decide +kernel⟩
  · exact ⟨291,668,1328,1273,by constructor <;> decide +kernel,
      table 1461 98 401 326 1942 1825 114 965,by decide +kernel⟩
  · exact ⟨1212,713,388,2700,by constructor <;> decide +kernel,
      table 568 1935 1212 523 1067 764 1903 1208,by decide +kernel⟩
  · exact ⟨900,471,1358,981,by constructor <;> decide +kernel,
      table 976 944 880 1296 1392 784 1488 1456,by decide +kernel⟩
  · exact ⟨1003,1400,747,1223,by constructor <;> decide +kernel,
      table 1707 1564 1784 1359 1560 975 235 60,by decide +kernel⟩
  · exact ⟨548,775,423,2987,by constructor <;> decide +kernel,
      table 858 826 1274 666 522 1130 1450 1482,by decide +kernel⟩
  · exact ⟨943,634,64,2570,by constructor <;> decide +kernel,
      table 1726 1502 681 1993 558 334 1369 57,by decide +kernel⟩
  · exact ⟨1309,393,69,2543,by constructor <;> decide +kernel,
      table 718 1998 1561 793 254 1022 329 585,by decide +kernel⟩
  · exact ⟨1609,1257,123,2560,by constructor <;> decide +kernel,
      table 1151 456 507 1868 1804 475 328 671,by decide +kernel⟩
  · exact ⟨1445,1564,1276,2147,by constructor <;> decide +kernel,
      table 199 1703 775 871 1287 1383 1735 167,by decide +kernel⟩
  · exact ⟨454,1657,22,2530,by constructor <;> decide +kernel,
      table 1556 1300 1443 1699 1492 212 1283 3,by decide +kernel⟩
  · exact ⟨835,140,1774,3704,by constructor <;> decide +kernel,
      table 1374 94 1929 649 366 622 1753 1497,by decide +kernel⟩

def strongPrimes : List ℕ := [11,17,19,23,31,43,47,53,59,61]

theorem strong_table (p : ℕ) (hp : p ∈ strongPrimes) : Strong p := by
  simp only [strongPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,⟨0,4⟩,⟨2,0⟩,⟨5,0⟩,⟨0,7⟩,by constructor <;> decide +kernel,
      table 1715 979 196 932 1715 979 932 196,by decide +kernel⟩
  · exact ⟨3,⟨4,0⟩,⟨7,0⟩,⟨0,3⟩,⟨0,15⟩,by constructor <;> decide +kernel,
      table 471 471 1239 1239 695 695 439 439,by decide +kernel⟩
  · exact ⟨2,⟨0,3⟩,⟨0,6⟩,⟨4,9⟩,⟨15,9⟩,by constructor <;> decide +kernel,
      table 151 247 823 1367 1367 823 247 151,by decide +kernel⟩
  · exact ⟨5,⟨0,3⟩,⟨0,7⟩,⟨7,6⟩,⟨16,6⟩,by constructor <;> decide +kernel,
      table 16 1648 1744 1712 1712 1744 1648 16,by decide +kernel⟩
  · exact ⟨3,⟨0,14⟩,⟨0,6⟩,⟨1,5⟩,⟨30,5⟩,by constructor <;> decide +kernel,
      table 119 1655 1303 791 791 1303 1655 119,by decide +kernel⟩
  · exact ⟨2,⟨0,8⟩,⟨12,0⟩,⟨19,0⟩,⟨0,31⟩,by constructor <;> decide +kernel,
      table 1072 560 592 1104 1072 560 1104 592,by decide +kernel⟩
  · exact ⟨5,⟨0,13⟩,⟨0,12⟩,⟨45,11⟩,⟨2,11⟩,by constructor <;> decide +kernel,
      table 7 103 1447 967 967 1447 103 7,by decide +kernel⟩
  · exact ⟨2,⟨23,0⟩,⟨11,0⟩,⟨0,3⟩,⟨0,47⟩,by constructor <;> decide +kernel,
      table 1888 1888 352 352 352 352 1888 1888,by decide +kernel⟩
  · exact ⟨2,⟨0,18⟩,⟨29,0⟩,⟨0,7⟩,⟨13,0⟩,by constructor <;> decide +kernel,
      table 1380 4 1555 1395 4 1380 1555 1395,by decide +kernel⟩
  · exact ⟨2,⟨11,0⟩,⟨25,0⟩,⟨0,9⟩,⟨0,56⟩,by constructor <;> decide +kernel,
      table 1975 1975 1207 1207 727 727 2007 2007,by decide +kernel⟩

end UnitDistance.MixedTower.Base.Checks
