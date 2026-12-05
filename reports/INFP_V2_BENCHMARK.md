# Fleet-Wide `.infp v2` Proof-DAG Transport Benchmark

- Generated: `2026-12-05 22:40:45Z`
- Standalone zero-heap decompressor: `build/info_decomp` (`51,496 B`, 0 heap, 0 `leanshared`)
- Compiled Pure-Init `.olean` libraries verified: **69 / 69 SHA-256 bit-exact** (`7,931` total exported declarations, `0` failed SHA-256 checks)
- Wave 3 Frontier & Soundness certificates verified: **6 / 6** (`SettlementCascade`, `Meta.WormholeWave3Theory`, `Crystal.ApnSboxCert`, `Crystal.DnfSensitivityCert`, `Math.FrontierWitnessCert`, `Qua.Wave3QeccCliffordTCert`)
- Dominance score: `.infp v2 < lzma -9` on **69/69** modules, `< zstd -19` on **69/69**, `< gzip -9` on **69/69**

## 1. Fleet Aggregate Summary

| Scope | Modules | Decls | `.olean` Sum | Canonical DAG JSON | `gzip -9` | `zstd -19` | `lzma -9` | `.infp v1` | `.infp v2` | Ratio vs JSON | Ratio vs `.olean` | vs `lzma -9` | vs `zstd -19` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Full `nature` Fleet** | 69 | 7,931 | 142,559,368 B | 20,688,897 B | 4,948,873 B | 3,607,168 B | 3,314,360 B | 2,488,603 B | **1,394,867 B** | `14.83x` | `102.20x` | `+57.9%` | `+61.3%` |
| **Wave 3 Certificates** | 6 | 471 | 7,862,608 B | 653,829 B | 168,557 B | 125,022 B | 115,304 B | 82,694 B | **57,753 B** | `11.32x` | `136.14x` | `+49.9%` | `+53.8%` |

## 2. Wave 3 Certificates (SHA-256 Bit-Exact via `build/info_decomp`)

| Repo | Module | Decls | `.olean` | DAG JSON | `gzip -9` | `zstd -19` | `lzma -9` | `.infp v1` | `.infp v2` | Hot Macros | vs `lzma -9` | SHA-256 Prefix |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `Verify` | `SettlementCascade` | 82 | 468,800 B | 110,908 B | 30,264 B | 23,814 B | 22,252 B | 15,449 B | **11,459 B** | 244 | `+48.5%` | `57d01e820a54..` |
| `META` | `Meta.WormholeWave3Theory` | 51 | 1,427,648 B | 120,258 B | 32,859 B | 25,023 B | 23,240 B | 16,242 B | **11,850 B** | 319 | `+49.0%` | `ad8dce1885e4..` |
| `Crystal` | `Crystal.ApnSboxCert` | 11 | 406,160 B | 15,253 B | 4,810 B | 4,209 B | 4,004 B | 2,919 B | **2,423 B** | 43 | `+39.5%` | `c98de6c8c1ad..` |
| `Crystal` | `Crystal.DnfSensitivityCert` | 66 | 1,786,168 B | 80,422 B | 22,106 B | 17,332 B | 16,048 B | 11,419 B | **8,864 B** | 191 | `+44.8%` | `ecd95631f69e..` |
| `MATH` | `Math.FrontierWitnessCert` | 24 | 955,576 B | 44,294 B | 11,983 B | 9,350 B | 8,472 B | 6,350 B | **4,585 B** | 82 | `+45.9%` | `1a2bc67e6882..` |
| `QUA` | `Qua.Wave3QeccCliffordTCert` | 237 | 2,818,256 B | 282,694 B | 66,535 B | 45,294 B | 41,288 B | 30,315 B | **18,572 B** | 496 | `+55.0%` | `9b3df953d0a2..` |

## 3. Full `nature` Pure-Init `.olean` Fleet (69 Libraries, 34,832 Hoisted Hot Macros)

| Repo | Module | Tag | Decls | `.olean` | DAG JSON | `gzip -9` | `zstd -19` | `lzma -9` | `.infp v1` | `.infp v2` | Ratio vs JSON | vs `lzma -9` | SHA-256 |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `Verify` | `SettlementCascade` | `Wave3` | 82 | 468,800 B | 110,908 B | 30,264 B | 23,814 B | 22,252 B | 15,449 B | **11,459 B** | `9.68x` | `+48.5%` | `EXACT` |
| `META` | `Meta.WormholeWave3Theory` | `Wave3` | 51 | 1,427,648 B | 120,258 B | 32,859 B | 25,023 B | 23,240 B | 16,242 B | **11,850 B** | `10.15x` | `+49.0%` | `EXACT` |
| `Crystal` | `Crystal.ApnSboxCert` | `Wave3` | 11 | 406,160 B | 15,253 B | 4,810 B | 4,209 B | 4,004 B | 2,919 B | **2,423 B** | `6.30x` | `+39.5%` | `EXACT` |
| `Crystal` | `Crystal.DnfSensitivityCert` | `Wave3` | 66 | 1,786,168 B | 80,422 B | 22,106 B | 17,332 B | 16,048 B | 11,419 B | **8,864 B** | `9.07x` | `+44.8%` | `EXACT` |
| `MATH` | `Math.FrontierWitnessCert` | `Wave3` | 24 | 955,576 B | 44,294 B | 11,983 B | 9,350 B | 8,472 B | 6,350 B | **4,585 B** | `9.66x` | `+45.9%` | `EXACT` |
| `QUA` | `Qua.Wave3QeccCliffordTCert` | `Wave3` | 237 | 2,818,256 B | 282,694 B | 66,535 B | 45,294 B | 41,288 B | 30,315 B | **18,572 B** | `15.22x` | `+55.0%` | `EXACT` |
| `INFO` | `Info.Theory` | `Core` | 481 | 19,222,680 B | 583,769 B | 144,228 B | 111,119 B | 103,340 B | 75,162 B | **54,180 B** | `10.77x` | `+47.6%` | `EXACT` |
| `FLOW` | `Flow.Math` | `Core` | 373 | 10,007,576 B | 601,162 B | 152,416 B | 116,667 B | 108,604 B | 79,227 B | **54,205 B** | `11.09x` | `+50.1%` | `EXACT` |
| `FLOW` | `Flow.SboxCertBundle` | `Core` | 84 | 1,199,568 B | 97,322 B | 26,021 B | 20,387 B | 19,044 B | 13,703 B | **10,279 B** | `9.47x` | `+46.0%` | `EXACT` |
| `SOUND` | `Sound.Theory` | `Domain` | 961 | 11,915,816 B | 1,789,020 B | 419,182 B | 306,761 B | 281,528 B | 213,356 B | **125,665 B** | `14.24x` | `+55.4%` | `EXACT` |
| `PHY` | `Phy.Noether` | `Domain` | 382 | 17,699,616 B | 2,582,552 B | 600,950 B | 415,357 B | 371,932 B | 289,805 B | **132,723 B** | `19.46x` | `+64.3%` | `EXACT` |
| `PHY` | `Phy.HigherDimFrontier` | `Domain` | 192 | 2,970,184 B | 337,637 B | 84,920 B | 63,476 B | 58,616 B | 40,731 B | **27,258 B** | `12.39x` | `+53.5%` | `EXACT` |
| `PHY/gauge` | `PhyGauge` | `Domain` | 729 | 2,256 B | 2,836,425 B | 691,817 B | 525,251 B | 487,876 B | 354,012 B | **219,163 B** | `12.94x` | `+55.1%` | `EXACT` |
| `MATH` | `Math.Theory` | `Domain` | 1,826 | 23,635,448 B | 2,603,002 B | 622,556 B | 469,709 B | 436,860 B | 329,186 B | **208,742 B** | `12.47x` | `+52.2%` | `EXACT` |
| `Crystal` | `Crystal.CrystalTheory` | `Domain` | 13 | 2,912,440 B | 13,006 B | 3,997 B | 3,548 B | 3,380 B | 2,459 B | **2,128 B** | `6.11x` | `+37.0%` | `EXACT` |
| `Crystal` | `Crystal.MdsDiffusionCert` | `Domain` | 38 | 480,080 B | 52,089 B | 13,733 B | 10,785 B | 9,968 B | 7,121 B | **5,541 B** | `9.40x` | `+44.4%` | `EXACT` |
| `Crystal` | `Crystal.Wave2Protocol` | `Domain` | 15 | 166,176 B | 36,473 B | 10,525 B | 8,646 B | 7,972 B | 5,641 B | **4,538 B** | `8.04x` | `+43.1%` | `EXACT` |
| `META` | `Meta.MetaKernel` | `Domain` | 37 | 340,512 B | 46,763 B | 13,603 B | 11,141 B | 10,280 B | 7,322 B | **5,743 B** | `8.14x` | `+44.1%` | `EXACT` |
| `META` | `Meta.WormholeUnifiedTheory` | `Domain` | 48 | 943,056 B | 102,993 B | 27,368 B | 21,439 B | 20,020 B | 14,302 B | **10,578 B** | `9.74x` | `+47.2%` | `EXACT` |
| `META` | `Meta.WormholeWave4Theory` | `Wave4` | 28 | 514,680 B | 90,882 B | 24,747 B | 19,277 B | 18,068 B | 12,588 B | **9,643 B** | `9.42x` | `+46.6%` | `EXACT` |
| `Verify` | `VerifyCore` | `Domain` | 133 | 738,920 B | 95,378 B | 25,586 B | 19,690 B | 18,360 B | 13,156 B | **9,846 B** | `9.69x` | `+46.4%` | `EXACT` |
| `LEX` | `Lex.LexSoundness` | `Domain` | 40 | 342,568 B | 38,703 B | 11,177 B | 9,228 B | 8,544 B | 6,202 B | **4,903 B** | `7.89x` | `+42.6%` | `EXACT` |
| `Time` | `Time.TimeSoundness` | `Domain` | 78 | 469,832 B | 62,441 B | 16,965 B | 13,927 B | 12,764 B | 9,209 B | **7,407 B** | `8.43x` | `+42.0%` | `EXACT` |
| `Aegis` | `Aegis.AegisTheory` | `Domain` | 172 | 996,248 B | 173,143 B | 44,848 B | 34,434 B | 31,984 B | 23,031 B | **17,289 B** | `10.01x` | `+45.9%` | `EXACT` |
| `Auditor` | `Auditor.CryptoCerts` | `Domain` | 11 | 1,011,032 B | 82,136 B | 21,464 B | 16,400 B | 15,308 B | 10,678 B | **7,624 B** | `10.77x` | `+50.2%` | `EXACT` |
| `BLOOM` | `BloomInvariants` | `Domain` | 69 | 1,268,144 B | 102,202 B | 27,793 B | 21,591 B | 20,144 B | 14,184 B | **10,567 B** | `9.67x` | `+47.5%` | `EXACT` |
| `CELL` | `Cell.CellCert` | `Domain` | 59 | 871,832 B | 119,488 B | 32,999 B | 25,690 B | 23,944 B | 16,865 B | **12,174 B** | `9.82x` | `+49.2%` | `EXACT` |
| `Compliance` | `Compliance.ComplianceTheory` | `Domain` | 136 | 985,248 B | 220,770 B | 50,807 B | 37,312 B | 34,428 B | 25,646 B | **16,793 B** | `13.15x` | `+51.2%` | `EXACT` |
| `DESIGN` | `Design.DesignTheory` | `Domain` | 55 | 558,496 B | 65,860 B | 17,073 B | 13,594 B | 12,656 B | 9,038 B | **7,234 B** | `9.10x` | `+42.8%` | `EXACT` |
| `Discover` | `FrontierCerts` | `Domain` | 40 | 611,976 B | 38,308 B | 10,629 B | 8,942 B | 8,224 B | 6,129 B | **4,945 B** | `7.75x` | `+39.9%` | `EXACT` |
| `Discover` | `FleetFrontierCerts` | `Domain` | 97 | 1,779,592 B | 138,776 B | 35,923 B | 27,492 B | 25,544 B | 18,850 B | **14,403 B** | `9.64x` | `+43.6%` | `EXACT` |
| `ELE` | `EleCert` | `Domain` | 67 | 1,762,328 B | 272,984 B | 74,758 B | 58,008 B | 53,872 B | 36,956 B | **25,702 B** | `10.62x` | `+52.3%` | `EXACT` |
| `ECON` | `EconCert` | `Domain` | 136 | 3,899,528 B | 586,433 B | 152,756 B | 116,458 B | 108,284 B | 75,189 B | **50,015 B** | `11.73x` | `+53.8%` | `EXACT` |
| `ECON` | `EconIbnrAsl` | `Domain` | 29 | 1,073,368 B | 163,467 B | 43,304 B | 33,144 B | 30,836 B | 20,447 B | **14,601 B** | `11.20x` | `+52.6%` | `EXACT` |
| `CHEM` | `ChemCert` | `Domain` | 26 | 1,317,896 B | 157,044 B | 43,075 B | 32,924 B | 30,596 B | 20,964 B | **14,893 B** | `10.54x` | `+51.3%` | `EXACT` |
| `CHEM` | `MolecularBundle` | `Domain` | 71 | 1,812,080 B | 275,667 B | 74,792 B | 57,954 B | 53,988 B | 36,980 B | **26,138 B** | `10.55x` | `+51.6%` | `EXACT` |
| `EVAL` | `Eval.EvalV4Theory` | `Domain` | 87 | 2,260,000 B | 76,861 B | 20,596 B | 16,464 B | 15,332 B | 11,145 B | **8,727 B** | `8.81x` | `+43.1%` | `EXACT` |
| `NODE` | `Node.Theory` | `Domain` | 368 | 10,929,544 B | 4,940,241 B | 1,062,696 B | 696,037 B | 625,452 B | 512,427 B | **146,055 B** | `33.82x` | `+76.6%` | `EXACT` |
| `QUA` | `Qua.QeccCliffordT` | `Domain` | 282 | 4,219,472 B | 370,022 B | 92,984 B | 68,345 B | 63,152 B | 46,065 B | **29,519 B** | `12.54x` | `+53.3%` | `EXACT` |
| `ROBO` | `RoboSafety` | `Domain` | 15 | 193,624 B | 24,611 B | 7,444 B | 6,329 B | 5,916 B | 4,194 B | **3,434 B** | `7.17x` | `+42.0%` | `EXACT` |
| `CHEM` | `CertH2R14` | `Extra` | 35 | 273,408 B | 16,109 B | 4,482 B | 3,698 B | 3,552 B | 2,551 B | **1,970 B** | `8.18x` | `+44.5%` | `EXACT` |
| `CHEM` | `CertH2R50` | `Extra` | 35 | 269,632 B | 15,966 B | 4,464 B | 3,694 B | 3,540 B | 2,551 B | **1,987 B** | `8.04x` | `+43.9%` | `EXACT` |
| `CHEM` | `CertH4Ry20` | `Extra` | 35 | 1,259,920 B | 35,270 B | 9,246 B | 6,883 B | 6,400 B | 4,668 B | **3,026 B** | `11.66x` | `+52.7%` | `EXACT` |
| `ECON` | `CertEconAdverse` | `Extra` | 7 | 79,616 B | 6,377 B | 1,920 B | 1,668 B | 1,628 B | 1,129 B | **946 B** | `6.74x` | `+41.9%` | `EXACT` |
| `ECON` | `CertEconAgency` | `Extra` | 6 | 49,992 B | 5,868 B | 1,851 B | 1,638 B | 1,620 B | 1,086 B | **929 B** | `6.32x` | `+42.7%` | `EXACT` |
| `ECON` | `CertEconArbBidAsk` | `Extra` | 5 | 38,864 B | 3,698 B | 1,287 B | 1,208 B | 1,216 B | 821 B | **764 B** | `4.84x` | `+37.2%` | `EXACT` |
| `ECON` | `CertEconClearing` | `Extra` | 10 | 117,192 B | 7,219 B | 2,100 B | 1,826 B | 1,752 B | 1,261 B | **1,026 B** | `7.04x` | `+41.4%` | `EXACT` |
| `ECON` | `CertEconCopulaObs` | `Extra` | 3 | 25,736 B | 5,178 B | 1,773 B | 1,642 B | 1,624 B | 1,112 B | **1,015 B** | `5.10x` | `+37.5%` | `EXACT` |
| `ECON` | `CertEconFisherEq` | `Extra` | 6 | 68,760 B | 4,755 B | 1,530 B | 1,403 B | 1,400 B | 933 B | **802 B** | `5.93x` | `+42.7%` | `EXACT` |
| `ECON` | `CertEconInstRaw` | `Extra` | 3 | 17,112 B | 4,583 B | 1,574 B | 1,422 B | 1,412 B | 990 B | **855 B** | `5.36x` | `+39.4%` | `EXACT` |
| `ECON` | `CertEconInstRepaired` | `Extra` | 2 | 8,288 B | 1,707 B | 704 B | 691 B | 736 B | 456 B | **441 B** | `3.87x` | `+40.1%` | `EXACT` |
| `ECON` | `CertEconMargin` | `Extra` | 6 | 64,024 B | 4,215 B | 1,309 B | 1,179 B | 1,148 B | 755 B | **679 B** | `6.21x` | `+40.9%` | `EXACT` |
| `ECON` | `CertEconMechVcg` | `Extra` | 4 | 85,352 B | 4,614 B | 1,560 B | 1,412 B | 1,404 B | 946 B | **857 B** | `5.38x` | `+39.0%` | `EXACT` |
| `ECON` | `CertEconMotSos` | `Extra` | 15 | 236,272 B | 11,884 B | 3,350 B | 2,776 B | 2,632 B | 1,913 B | **1,427 B** | `8.33x` | `+45.8%` | `EXACT` |
| `ECON` | `CertEconMsDeficit` | `Extra` | 1 | 23,664 B | 3,993 B | 1,458 B | 1,358 B | 1,356 B | 924 B | **836 B** | `4.78x` | `+38.3%` | `EXACT` |
| `ECON` | `CertEconRiskDro` | `Extra` | 9 | 78,000 B | 7,567 B | 2,386 B | 2,154 B | 2,100 B | 1,467 B | **1,316 B** | `5.75x` | `+37.3%` | `EXACT` |
| `ECON` | `CertEconSniperUpgrade` | `Extra` | 5 | 17,216 B | 2,475 B | 867 B | 831 B | 864 B | 566 B | **511 B** | `4.84x` | `+40.9%` | `EXACT` |
| `ELE` | `CertCktSic800v` | `Extra` | 6 | 27,632 B | 3,372 B | 1,153 B | 1,104 B | 1,116 B | 745 B | **683 B** | `4.94x` | `+38.8%` | `EXACT` |
| `ELE` | `CertDiscoveredWb2Sos` | `Extra` | 11 | 242,712 B | 11,314 B | 3,426 B | 2,850 B | 2,732 B | 1,979 B | **1,509 B** | `7.50x` | `+44.8%` | `EXACT` |
| `ELE` | `CertEmBodeFano` | `Extra` | 7 | 107,400 B | 5,891 B | 1,827 B | 1,566 B | 1,500 B | 1,071 B | **839 B** | `7.02x` | `+44.1%` | `EXACT` |
| `ELE` | `CertEmKyp3Port` | `Extra` | 7 | 636,424 B | 18,194 B | 5,041 B | 3,871 B | 3,596 B | 2,591 B | **1,554 B** | `11.71x` | `+56.8%` | `EXACT` |
| `ELE` | `CertEmKypEnforce` | `Extra` | 7 | 313,952 B | 10,186 B | 2,960 B | 2,430 B | 2,276 B | 1,648 B | **1,111 B** | `9.17x` | `+51.2%` | `EXACT` |
| `ELE` | `CertEmMaxwellBound` | `Extra` | 8 | 300,024 B | 11,386 B | 3,360 B | 2,787 B | 2,660 B | 1,869 B | **1,446 B** | `7.87x` | `+45.6%` | `EXACT` |
| `ELE` | `CertEmMicrostrip` | `Extra` | 12 | 103,112 B | 8,125 B | 2,442 B | 2,156 B | 2,108 B | 1,461 B | **1,291 B** | `6.29x` | `+38.8%` | `EXACT` |
| `ELE` | `CertEmWilkinson` | `Extra` | 12 | 191,216 B | 10,294 B | 3,039 B | 2,619 B | 2,528 B | 1,776 B | **1,460 B** | `7.05x` | `+42.2%` | `EXACT` |
| `ELE` | `CertGridChordal` | `Extra` | 8 | 716,944 B | 21,686 B | 6,413 B | 5,178 B | 4,852 B | 3,568 B | **2,519 B** | `8.61x` | `+48.1%` | `EXACT` |
| `ELE` | `CertGridIeee3Opf` | `Extra` | 10 | 195,208 B | 9,399 B | 2,914 B | 2,550 B | 2,440 B | 1,761 B | **1,444 B** | `6.51x` | `+40.8%` | `EXACT` |
| `ELE` | `CertGridIeee9Stab` | `Extra` | 5 | 18,128 B | 2,557 B | 905 B | 860 B | 888 B | 588 B | **542 B** | `4.72x` | `+39.0%` | `EXACT` |
| `ELE` | `CertMotorIpmsm` | `Extra` | 2 | 19,144 B | 3,556 B | 1,243 B | 1,166 B | 1,160 B | 753 B | **674 B** | `5.28x` | `+41.9%` | `EXACT` |
