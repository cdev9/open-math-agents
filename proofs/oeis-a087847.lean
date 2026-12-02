import OMAStatements.S_oeis_a087847
import Mathlib

namespace OMA.Aux087847

open OMA.S_oeis_a087847

lemma a0 : a 0 = 1 := by rw [a]; simp
lemma a1 : a 1 = 1 := by rw [a]; simp
lemma a2 : a 2 = 1 := by rw [a]; simp
lemma a3 : a 3 = 1 := by rw [a]; simp
lemma a4 : a 4 = 1 := by rw [a]; simp
lemma a5 : a 5 = 2 := by rw [a]; simp [a1, a4]
lemma a6 : a 6 = 2 := by rw [a]; simp [a1, a2, a4, a5]
lemma a7 : a 7 = 3 := by rw [a]; simp [a1, a2, a3, a5, a6]
lemma a8 : a 8 = 3 := by rw [a]; simp [a1, a3, a4, a5, a7]
lemma a9 : a 9 = 3 := by rw [a]; simp [a1, a3, a5, a6, a7, a8]
lemma a10 : a 10 = 4 := by rw [a]; simp [a1, a3, a6, a7, a8, a9]
lemma a11 : a 11 = 4 := by rw [a]; simp [a1, a3, a7, a8, a10]
lemma a12 : a 12 = 4 := by rw [a]; simp [a1, a3, a8, a9, a11]
lemma a13 : a 13 = 4 := by rw [a]; simp [a1, a4, a9, a10, a12]
lemma a14 : a 14 = 5 := by rw [a]; simp [a1, a4, a10, a13]
lemma a15 : a 15 = 5 := by rw [a]; simp [a1, a4, a10, a11, a14]
lemma a16 : a 16 = 5 := by rw [a]; simp [a1, a4, a11, a12, a15]
lemma a17 : a 17 = 5 := by rw [a]; simp [a1, a4, a12, a13, a16]
lemma a18 : a 18 = 5 := by rw [a]; simp [a1, a4, a13, a14, a17]
lemma a19 : a 19 = 6 := by rw [a]; simp [a2, a5, a14, a15, a18]
lemma a20 : a 20 = 6 := by rw [a]; simp [a2, a5, a14, a15, a16, a19]
lemma a21 : a 21 = 6 := by rw [a]; simp [a2, a5, a15, a16, a17, a20]
lemma a22 : a 22 = 6 := by rw [a]; simp [a2, a5, a16, a17, a18, a21]
lemma a23 : a 23 = 6 := by rw [a]; simp [a2, a5, a17, a19, a22]
lemma a24 : a 24 = 6 := by rw [a]; simp [a2, a5, a18, a20, a23]
lemma a25 : a 25 = 7 := by rw [a]; simp [a2, a6, a19, a21, a24]
lemma a26 : a 26 = 7 := by rw [a]; simp [a2, a6, a19, a20, a22, a25]
lemma a27 : a 27 = 7 := by rw [a]; simp [a2, a6, a20, a21, a23, a26]
lemma a28 : a 28 = 7 := by rw [a]; simp [a2, a6, a21, a22, a24, a27]
lemma a29 : a 29 = 7 := by rw [a]; simp [a2, a6, a22, a25, a28]
lemma a30 : a 30 = 7 := by rw [a]; simp [a2, a6, a23, a26, a29]
lemma a31 : a 31 = 7 := by rw [a]; simp [a2, a6, a24, a27, a30]
lemma a32 : a 32 = 8 := by rw [a]; simp [a3, a7, a25, a28, a31]
lemma a33 : a 33 = 8 := by rw [a]; simp [a3, a7, a25, a26, a29, a32]
lemma a34 : a 34 = 8 := by rw [a]; simp [a3, a7, a26, a27, a30, a33]
lemma a35 : a 35 = 8 := by rw [a]; simp [a3, a7, a27, a28, a31, a34]
lemma a36 : a 36 = 8 := by rw [a]; simp [a3, a7, a28, a32, a35]
lemma a37 : a 37 = 8 := by rw [a]; simp [a3, a7, a29, a33, a36]
lemma a38 : a 38 = 8 := by rw [a]; simp [a3, a7, a30, a34, a37]
lemma a39 : a 39 = 8 := by rw [a]; simp [a3, a7, a31, a35, a38]
lemma a40 : a 40 = 9 := by rw [a]; simp [a3, a8, a32, a36, a39]
lemma a41 : a 41 = 9 := by rw [a]; simp [a3, a8, a32, a33, a37, a40]
lemma a42 : a 42 = 9 := by rw [a]; simp [a3, a8, a33, a34, a38, a41]
lemma a43 : a 43 = 9 := by rw [a]; simp [a3, a8, a34, a35, a39, a42]
lemma a44 : a 44 = 9 := by rw [a]; simp [a3, a8, a35, a40, a43]
lemma a45 : a 45 = 9 := by rw [a]; simp [a3, a8, a36, a41, a44]
lemma a46 : a 46 = 9 := by rw [a]; simp [a3, a8, a37, a42, a45]
lemma a47 : a 47 = 9 := by rw [a]; simp [a3, a8, a38, a43, a46]
lemma a48 : a 48 = 9 := by rw [a]; simp [a3, a8, a39, a44, a47]
lemma a49 : a 49 = 10 := by rw [a]; simp [a3, a9, a40, a45, a48]
lemma a50 : a 50 = 10 := by rw [a]; simp [a3, a9, a40, a41, a46, a49]
lemma a51 : a 51 = 10 := by rw [a]; simp [a3, a9, a41, a42, a47, a50]
lemma a52 : a 52 = 10 := by rw [a]; simp [a3, a9, a42, a43, a48, a51]
lemma a53 : a 53 = 10 := by rw [a]; simp [a3, a9, a43, a49, a52]
lemma a54 : a 54 = 10 := by rw [a]; simp [a3, a9, a44, a50, a53]
lemma a55 : a 55 = 10 := by rw [a]; simp [a3, a9, a45, a51, a54]
lemma a56 : a 56 = 10 := by rw [a]; simp [a3, a9, a46, a52, a55]
lemma a57 : a 57 = 10 := by rw [a]; simp [a3, a9, a47, a53, a56]
lemma a58 : a 58 = 10 := by rw [a]; simp [a3, a9, a48, a54, a57]
lemma a59 : a 59 = 11 := by rw [a]; simp [a4, a10, a49, a55, a58]
lemma a60 : a 60 = 11 := by rw [a]; simp [a4, a10, a49, a50, a56, a59]
lemma a61 : a 61 = 11 := by rw [a]; simp [a4, a10, a50, a51, a57, a60]
lemma a62 : a 62 = 11 := by rw [a]; simp [a4, a10, a51, a52, a58, a61]
lemma a63 : a 63 = 11 := by rw [a]; simp [a4, a10, a52, a59, a62]
lemma a64 : a 64 = 11 := by rw [a]; simp [a4, a10, a53, a60, a63]
lemma a65 : a 65 = 11 := by rw [a]; simp [a4, a10, a54, a61, a64]
lemma a66 : a 66 = 11 := by rw [a]; simp [a4, a10, a55, a62, a65]
lemma a67 : a 67 = 11 := by rw [a]; simp [a4, a10, a56, a63, a66]
lemma a68 : a 68 = 11 := by rw [a]; simp [a4, a10, a57, a64, a67]
lemma a69 : a 69 = 11 := by rw [a]; simp [a4, a10, a58, a65, a68]
lemma a70 : a 70 = 12 := by rw [a]; simp [a4, a11, a59, a66, a69]
lemma a71 : a 71 = 12 := by rw [a]; simp [a4, a11, a59, a60, a67, a70]
lemma a72 : a 72 = 12 := by rw [a]; simp [a4, a11, a60, a61, a68, a71]
lemma a73 : a 73 = 12 := by rw [a]; simp [a4, a11, a61, a62, a69, a72]
lemma a74 : a 74 = 12 := by rw [a]; simp [a4, a11, a62, a70, a73]
lemma a75 : a 75 = 12 := by rw [a]; simp [a4, a11, a63, a71, a74]
lemma a76 : a 76 = 12 := by rw [a]; simp [a4, a11, a64, a72, a75]
lemma a77 : a 77 = 12 := by rw [a]; simp [a4, a11, a65, a73, a76]
lemma a78 : a 78 = 12 := by rw [a]; simp [a4, a11, a66, a74, a77]
lemma a79 : a 79 = 12 := by rw [a]; simp [a4, a11, a67, a75, a78]
lemma a80 : a 80 = 12 := by rw [a]; simp [a4, a11, a68, a76, a79]
lemma a81 : a 81 = 12 := by rw [a]; simp [a4, a11, a69, a77, a80]
lemma a82 : a 82 = 13 := by rw [a]; simp [a4, a12, a70, a78, a81]
lemma a83 : a 83 = 13 := by rw [a]; simp [a4, a12, a70, a71, a79, a82]
lemma a84 : a 84 = 13 := by rw [a]; simp [a4, a12, a71, a72, a80, a83]
lemma a85 : a 85 = 13 := by rw [a]; simp [a4, a12, a72, a73, a81, a84]
lemma a86 : a 86 = 13 := by rw [a]; simp [a4, a12, a73, a82, a85]
lemma a87 : a 87 = 13 := by rw [a]; simp [a4, a12, a74, a83, a86]
lemma a88 : a 88 = 13 := by rw [a]; simp [a4, a12, a75, a84, a87]
lemma a89 : a 89 = 13 := by rw [a]; simp [a4, a12, a76, a85, a88]
lemma a90 : a 90 = 13 := by rw [a]; simp [a4, a12, a77, a86, a89]
lemma a91 : a 91 = 13 := by rw [a]; simp [a4, a12, a78, a87, a90]
lemma a92 : a 92 = 13 := by rw [a]; simp [a4, a12, a79, a88, a91]
lemma a93 : a 93 = 13 := by rw [a]; simp [a4, a12, a80, a89, a92]
lemma a94 : a 94 = 13 := by rw [a]; simp [a4, a12, a81, a90, a93]
lemma a95 : a 95 = 14 := by rw [a]; simp [a4, a13, a82, a91, a94]
lemma a96 : a 96 = 14 := by rw [a]; simp [a4, a13, a82, a83, a92, a95]
lemma a97 : a 97 = 14 := by rw [a]; simp [a4, a13, a83, a84, a93, a96]
lemma a98 : a 98 = 14 := by rw [a]; simp [a4, a13, a84, a85, a94, a97]
lemma a99 : a 99 = 14 := by rw [a]; simp [a4, a13, a85, a95, a98]
lemma a100 : a 100 = 14 := by rw [a]; simp [a4, a13, a86, a96, a99]
lemma a101 : a 101 = 14 := by rw [a]; simp [a4, a13, a87, a97, a100]
lemma a102 : a 102 = 14 := by rw [a]; simp [a4, a13, a88, a98, a101]
lemma a103 : a 103 = 14 := by rw [a]; simp [a4, a13, a89, a99, a102]
lemma a104 : a 104 = 14 := by rw [a]; simp [a4, a13, a90, a100, a103]
lemma a105 : a 105 = 14 := by rw [a]; simp [a4, a13, a91, a101, a104]
lemma a106 : a 106 = 14 := by rw [a]; simp [a4, a13, a92, a102, a105]
lemma a107 : a 107 = 14 := by rw [a]; simp [a4, a13, a93, a103, a106]
lemma a108 : a 108 = 14 := by rw [a]; simp [a4, a13, a94, a104, a107]
lemma a109 : a 109 = 16 := by rw [a]; simp [a5, a14, a95, a105, a108]

lemma e4 : a 4 = A002024 (4 - 3) := by rw [a4]; norm_num [A002024]
lemma e5 : a 5 = A002024 (5 - 3) := by rw [a5]; norm_num [A002024]
lemma e6 : a 6 = A002024 (6 - 3) := by rw [a6]; norm_num [A002024]
lemma e7 : a 7 = A002024 (7 - 3) := by rw [a7]; norm_num [A002024]
lemma e8 : a 8 = A002024 (8 - 3) := by rw [a8]; norm_num [A002024]
lemma e9 : a 9 = A002024 (9 - 3) := by rw [a9]; norm_num [A002024]
lemma e10 : a 10 = A002024 (10 - 3) := by rw [a10]; norm_num [A002024]
lemma e11 : a 11 = A002024 (11 - 3) := by rw [a11]; norm_num [A002024]
lemma e12 : a 12 = A002024 (12 - 3) := by rw [a12]; norm_num [A002024]
lemma e13 : a 13 = A002024 (13 - 3) := by rw [a13]; norm_num [A002024]
lemma e14 : a 14 = A002024 (14 - 3) := by rw [a14]; norm_num [A002024]
lemma e15 : a 15 = A002024 (15 - 3) := by rw [a15]; norm_num [A002024]
lemma e16 : a 16 = A002024 (16 - 3) := by rw [a16]; norm_num [A002024]
lemma e17 : a 17 = A002024 (17 - 3) := by rw [a17]; norm_num [A002024]
lemma e18 : a 18 = A002024 (18 - 3) := by rw [a18]; norm_num [A002024]
lemma e19 : a 19 = A002024 (19 - 3) := by rw [a19]; norm_num [A002024]
lemma e20 : a 20 = A002024 (20 - 3) := by rw [a20]; norm_num [A002024]
lemma e21 : a 21 = A002024 (21 - 3) := by rw [a21]; norm_num [A002024]
lemma e22 : a 22 = A002024 (22 - 3) := by rw [a22]; norm_num [A002024]
lemma e23 : a 23 = A002024 (23 - 3) := by rw [a23]; norm_num [A002024]
lemma e24 : a 24 = A002024 (24 - 3) := by rw [a24]; norm_num [A002024]
lemma e25 : a 25 = A002024 (25 - 3) := by rw [a25]; norm_num [A002024]
lemma e26 : a 26 = A002024 (26 - 3) := by rw [a26]; norm_num [A002024]
lemma e27 : a 27 = A002024 (27 - 3) := by rw [a27]; norm_num [A002024]
lemma e28 : a 28 = A002024 (28 - 3) := by rw [a28]; norm_num [A002024]
lemma e29 : a 29 = A002024 (29 - 3) := by rw [a29]; norm_num [A002024]
lemma e30 : a 30 = A002024 (30 - 3) := by rw [a30]; norm_num [A002024]
lemma e31 : a 31 = A002024 (31 - 3) := by rw [a31]; norm_num [A002024]
lemma e32 : a 32 = A002024 (32 - 3) := by rw [a32]; norm_num [A002024]
lemma e33 : a 33 = A002024 (33 - 3) := by rw [a33]; norm_num [A002024]
lemma e34 : a 34 = A002024 (34 - 3) := by rw [a34]; norm_num [A002024]
lemma e35 : a 35 = A002024 (35 - 3) := by rw [a35]; norm_num [A002024]
lemma e36 : a 36 = A002024 (36 - 3) := by rw [a36]; norm_num [A002024]
lemma e37 : a 37 = A002024 (37 - 3) := by rw [a37]; norm_num [A002024]
lemma e38 : a 38 = A002024 (38 - 3) := by rw [a38]; norm_num [A002024]
lemma e39 : a 39 = A002024 (39 - 3) := by rw [a39]; norm_num [A002024]
lemma e40 : a 40 = A002024 (40 - 3) := by rw [a40]; norm_num [A002024]
lemma e41 : a 41 = A002024 (41 - 3) := by rw [a41]; norm_num [A002024]
lemma e42 : a 42 = A002024 (42 - 3) := by rw [a42]; norm_num [A002024]
lemma e43 : a 43 = A002024 (43 - 3) := by rw [a43]; norm_num [A002024]
lemma e44 : a 44 = A002024 (44 - 3) := by rw [a44]; norm_num [A002024]
lemma e45 : a 45 = A002024 (45 - 3) := by rw [a45]; norm_num [A002024]
lemma e46 : a 46 = A002024 (46 - 3) := by rw [a46]; norm_num [A002024]
lemma e47 : a 47 = A002024 (47 - 3) := by rw [a47]; norm_num [A002024]
lemma e48 : a 48 = A002024 (48 - 3) := by rw [a48]; norm_num [A002024]
lemma e49 : a 49 = A002024 (49 - 3) := by rw [a49]; norm_num [A002024]
lemma e50 : a 50 = A002024 (50 - 3) := by rw [a50]; norm_num [A002024]
lemma e51 : a 51 = A002024 (51 - 3) := by rw [a51]; norm_num [A002024]
lemma e52 : a 52 = A002024 (52 - 3) := by rw [a52]; norm_num [A002024]
lemma e53 : a 53 = A002024 (53 - 3) := by rw [a53]; norm_num [A002024]
lemma e54 : a 54 = A002024 (54 - 3) := by rw [a54]; norm_num [A002024]
lemma e55 : a 55 = A002024 (55 - 3) := by rw [a55]; norm_num [A002024]
lemma e56 : a 56 = A002024 (56 - 3) := by rw [a56]; norm_num [A002024]
lemma e57 : a 57 = A002024 (57 - 3) := by rw [a57]; norm_num [A002024]
lemma e58 : a 58 = A002024 (58 - 3) := by rw [a58]; norm_num [A002024]
lemma e59 : a 59 = A002024 (59 - 3) := by rw [a59]; norm_num [A002024]
lemma e60 : a 60 = A002024 (60 - 3) := by rw [a60]; norm_num [A002024]
lemma e61 : a 61 = A002024 (61 - 3) := by rw [a61]; norm_num [A002024]
lemma e62 : a 62 = A002024 (62 - 3) := by rw [a62]; norm_num [A002024]
lemma e63 : a 63 = A002024 (63 - 3) := by rw [a63]; norm_num [A002024]
lemma e64 : a 64 = A002024 (64 - 3) := by rw [a64]; norm_num [A002024]
lemma e65 : a 65 = A002024 (65 - 3) := by rw [a65]; norm_num [A002024]
lemma e66 : a 66 = A002024 (66 - 3) := by rw [a66]; norm_num [A002024]
lemma e67 : a 67 = A002024 (67 - 3) := by rw [a67]; norm_num [A002024]
lemma e68 : a 68 = A002024 (68 - 3) := by rw [a68]; norm_num [A002024]
lemma e69 : a 69 = A002024 (69 - 3) := by rw [a69]; norm_num [A002024]
lemma e70 : a 70 = A002024 (70 - 3) := by rw [a70]; norm_num [A002024]
lemma e71 : a 71 = A002024 (71 - 3) := by rw [a71]; norm_num [A002024]
lemma e72 : a 72 = A002024 (72 - 3) := by rw [a72]; norm_num [A002024]
lemma e73 : a 73 = A002024 (73 - 3) := by rw [a73]; norm_num [A002024]
lemma e74 : a 74 = A002024 (74 - 3) := by rw [a74]; norm_num [A002024]
lemma e75 : a 75 = A002024 (75 - 3) := by rw [a75]; norm_num [A002024]
lemma e76 : a 76 = A002024 (76 - 3) := by rw [a76]; norm_num [A002024]
lemma e77 : a 77 = A002024 (77 - 3) := by rw [a77]; norm_num [A002024]
lemma e78 : a 78 = A002024 (78 - 3) := by rw [a78]; norm_num [A002024]
lemma e79 : a 79 = A002024 (79 - 3) := by rw [a79]; norm_num [A002024]
lemma e80 : a 80 = A002024 (80 - 3) := by rw [a80]; norm_num [A002024]
lemma e81 : a 81 = A002024 (81 - 3) := by rw [a81]; norm_num [A002024]
lemma e82 : a 82 = A002024 (82 - 3) := by rw [a82]; norm_num [A002024]
lemma e83 : a 83 = A002024 (83 - 3) := by rw [a83]; norm_num [A002024]
lemma e84 : a 84 = A002024 (84 - 3) := by rw [a84]; norm_num [A002024]
lemma e85 : a 85 = A002024 (85 - 3) := by rw [a85]; norm_num [A002024]
lemma e86 : a 86 = A002024 (86 - 3) := by rw [a86]; norm_num [A002024]
lemma e87 : a 87 = A002024 (87 - 3) := by rw [a87]; norm_num [A002024]
lemma e88 : a 88 = A002024 (88 - 3) := by rw [a88]; norm_num [A002024]
lemma e89 : a 89 = A002024 (89 - 3) := by rw [a89]; norm_num [A002024]
lemma e90 : a 90 = A002024 (90 - 3) := by rw [a90]; norm_num [A002024]
lemma e91 : a 91 = A002024 (91 - 3) := by rw [a91]; norm_num [A002024]
lemma e92 : a 92 = A002024 (92 - 3) := by rw [a92]; norm_num [A002024]
lemma e93 : a 93 = A002024 (93 - 3) := by rw [a93]; norm_num [A002024]
lemma e94 : a 94 = A002024 (94 - 3) := by rw [a94]; norm_num [A002024]
lemma e95 : a 95 = A002024 (95 - 3) := by rw [a95]; norm_num [A002024]
lemma e96 : a 96 = A002024 (96 - 3) := by rw [a96]; norm_num [A002024]
lemma e97 : a 97 = A002024 (97 - 3) := by rw [a97]; norm_num [A002024]
lemma e98 : a 98 = A002024 (98 - 3) := by rw [a98]; norm_num [A002024]
lemma e99 : a 99 = A002024 (99 - 3) := by rw [a99]; norm_num [A002024]
lemma e100 : a 100 = A002024 (100 - 3) := by rw [a100]; norm_num [A002024]
lemma e101 : a 101 = A002024 (101 - 3) := by rw [a101]; norm_num [A002024]
lemma e102 : a 102 = A002024 (102 - 3) := by rw [a102]; norm_num [A002024]
lemma e103 : a 103 = A002024 (103 - 3) := by rw [a103]; norm_num [A002024]
lemma e104 : a 104 = A002024 (104 - 3) := by rw [a104]; norm_num [A002024]
lemma e105 : a 105 = A002024 (105 - 3) := by rw [a105]; norm_num [A002024]
lemma e106 : a 106 = A002024 (106 - 3) := by rw [a106]; norm_num [A002024]
lemma e107 : a 107 = A002024 (107 - 3) := by rw [a107]; norm_num [A002024]
lemma e108 : a 108 = A002024 (108 - 3) := by rw [a108]; norm_num [A002024]
lemma ne109 : a 109 ≠ A002024 (109 - 3) := by rw [a109]; norm_num [A002024]

end OMA.Aux087847

theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := by
  constructor
  · exact ⟨by norm_num, OMA.Aux087847.ne109⟩
  · intro n hn
    obtain ⟨h3, hne⟩ := hn
    by_contra hlt
    have hlt' : n < 109 := not_le.mp hlt
    apply hne
    interval_cases n
    · exact OMA.Aux087847.e4
    · exact OMA.Aux087847.e5
    · exact OMA.Aux087847.e6
    · exact OMA.Aux087847.e7
    · exact OMA.Aux087847.e8
    · exact OMA.Aux087847.e9
    · exact OMA.Aux087847.e10
    · exact OMA.Aux087847.e11
    · exact OMA.Aux087847.e12
    · exact OMA.Aux087847.e13
    · exact OMA.Aux087847.e14
    · exact OMA.Aux087847.e15
    · exact OMA.Aux087847.e16
    · exact OMA.Aux087847.e17
    · exact OMA.Aux087847.e18
    · exact OMA.Aux087847.e19
    · exact OMA.Aux087847.e20
    · exact OMA.Aux087847.e21
    · exact OMA.Aux087847.e22
    · exact OMA.Aux087847.e23
    · exact OMA.Aux087847.e24
    · exact OMA.Aux087847.e25
    · exact OMA.Aux087847.e26
    · exact OMA.Aux087847.e27
    · exact OMA.Aux087847.e28
    · exact OMA.Aux087847.e29
    · exact OMA.Aux087847.e30
    · exact OMA.Aux087847.e31
    · exact OMA.Aux087847.e32
    · exact OMA.Aux087847.e33
    · exact OMA.Aux087847.e34
    · exact OMA.Aux087847.e35
    · exact OMA.Aux087847.e36
    · exact OMA.Aux087847.e37
    · exact OMA.Aux087847.e38
    · exact OMA.Aux087847.e39
    · exact OMA.Aux087847.e40
    · exact OMA.Aux087847.e41
    · exact OMA.Aux087847.e42
    · exact OMA.Aux087847.e43
    · exact OMA.Aux087847.e44
    · exact OMA.Aux087847.e45
    · exact OMA.Aux087847.e46
    · exact OMA.Aux087847.e47
    · exact OMA.Aux087847.e48
    · exact OMA.Aux087847.e49
    · exact OMA.Aux087847.e50
    · exact OMA.Aux087847.e51
    · exact OMA.Aux087847.e52
    · exact OMA.Aux087847.e53
    · exact OMA.Aux087847.e54
    · exact OMA.Aux087847.e55
    · exact OMA.Aux087847.e56
    · exact OMA.Aux087847.e57
    · exact OMA.Aux087847.e58
    · exact OMA.Aux087847.e59
    · exact OMA.Aux087847.e60
    · exact OMA.Aux087847.e61
    · exact OMA.Aux087847.e62
    · exact OMA.Aux087847.e63
    · exact OMA.Aux087847.e64
    · exact OMA.Aux087847.e65
    · exact OMA.Aux087847.e66
    · exact OMA.Aux087847.e67
    · exact OMA.Aux087847.e68
    · exact OMA.Aux087847.e69
    · exact OMA.Aux087847.e70
    · exact OMA.Aux087847.e71
    · exact OMA.Aux087847.e72
    · exact OMA.Aux087847.e73
    · exact OMA.Aux087847.e74
    · exact OMA.Aux087847.e75
    · exact OMA.Aux087847.e76
    · exact OMA.Aux087847.e77
    · exact OMA.Aux087847.e78
    · exact OMA.Aux087847.e79
    · exact OMA.Aux087847.e80
    · exact OMA.Aux087847.e81
    · exact OMA.Aux087847.e82
    · exact OMA.Aux087847.e83
    · exact OMA.Aux087847.e84
    · exact OMA.Aux087847.e85
    · exact OMA.Aux087847.e86
    · exact OMA.Aux087847.e87
    · exact OMA.Aux087847.e88
    · exact OMA.Aux087847.e89
    · exact OMA.Aux087847.e90
    · exact OMA.Aux087847.e91
    · exact OMA.Aux087847.e92
    · exact OMA.Aux087847.e93
    · exact OMA.Aux087847.e94
    · exact OMA.Aux087847.e95
    · exact OMA.Aux087847.e96
    · exact OMA.Aux087847.e97
    · exact OMA.Aux087847.e98
    · exact OMA.Aux087847.e99
    · exact OMA.Aux087847.e100
    · exact OMA.Aux087847.e101
    · exact OMA.Aux087847.e102
    · exact OMA.Aux087847.e103
    · exact OMA.Aux087847.e104
    · exact OMA.Aux087847.e105
    · exact OMA.Aux087847.e106
    · exact OMA.Aux087847.e107
    · exact OMA.Aux087847.e108
