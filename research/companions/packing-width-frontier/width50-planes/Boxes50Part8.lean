import Bounds50
import Boxes50Part7
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node340 : Tree 2205 125 := .branch 1 8 node341 node344
theorem node340_ok : node340.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0) 1 8) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node341_ok,node344_ok⟩

def node345 : Tree 2205 125 := (.branch 1 4 (.branch 3 6 (.branch 5 1 (.branch 11 1 (.branch 0 3 .skip (.branch 1 2 .skip (.bad 588))) (.bad 314)) (.bad 334)) (.bad 310)) (.bad 564))
theorem node345_ok : node345.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0) 1 8)=true := by decide +kernel

def node339 : Tree 2205 125 := .branch 4 2 node340 node345
theorem node339_ok : node339.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node340_ok,node345_ok⟩

def node346 : Tree 2205 125 := (.branch 0 1 (.branch 3 6 (.branch 4 1 (.branch 5 1 (.branch 11 1 .skip (.bad 47)) (.bad 572)) (.bad 569)) (.bad 567)) (.bad 573))
theorem node346_ok : node346.valid bad endpoint (put (put (put lower 3 1) 3 5) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0)=true := by decide +kernel

def node338 : Tree 2205 125 := .branch 1 9 node339 node346
theorem node338_ok : node338.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node339_ok,node346_ok⟩

def node347 : Tree 2205 125 := (.branch 3 6 (.branch 1 5 (.branch 4 1 (.branch 5 1 (.branch 11 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 3 .skip (.bad 590))) (.branch 0 1 .skip (.bad 589))) (.bad 303)) (.bad 318)) (.bad 323)) (.bad 566)) (.bad 40))
theorem node347_ok : node347.valid bad endpoint (put (put (put lower 3 1) 3 5) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0)=true := by decide +kernel

def node337 : Tree 2205 125 := .branch 7 1 node338 node347
theorem node337_ok : node337.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node338_ok,node347_ok⟩

def node348 : Tree 2205 125 := (.branch 3 6 (.branch 1 5 (.branch 4 1 (.branch 5 1 (.branch 7 1 (.branch 11 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 591))) (.bad 299)) (.bad 319)) (.bad 320)) (.bad 571)) (.bad 565)) (.bad 37))
theorem node348_ok : node348.valid bad endpoint (put (put (put lower 3 1) 3 5) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9)=true := by decide +kernel

def node336 : Tree 2205 125 := .branch 6 1 node337 node348
theorem node336_ok : node336.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node337_ok,node348_ok⟩

def node349 : Tree 2205 125 := (.bad 287)
theorem node349_ok : node349.valid bad endpoint (put (put (put lower 3 1) 3 5) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2)=true := by decide +kernel

def node335 : Tree 2205 125 := .branch 1 10 node336 node349
theorem node335_ok : node335.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node336_ok,node349_ok⟩

def node350 : Tree 2205 125 := (.bad 32)
theorem node350_ok : node350.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3)=true := by decide +kernel

def node334 : Tree 2205 125 := .branch 4 3 node335 node350
theorem node334_ok : node334.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node335_ok,node350_ok⟩

def node351 : Tree 2205 125 := (.bad 311)
theorem node351_ok : node351.valid bad endpoint (put (put (put lower 3 1) 3 5) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1)=true := by decide +kernel

def node333 : Tree 2205 125 := .branch 4 4 node334 node351
theorem node333_ok : node333.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node334_ok,node351_ok⟩

def node352 : Tree 2205 125 := (.bad 38)
theorem node352_ok : node352.valid bad endpoint (put (put (put lower 3 1) 3 5) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1)=true := by decide +kernel

def node332 : Tree 2205 125 := .branch 6 2 node333 node352
theorem node332_ok : node332.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node333_ok,node352_ok⟩

def node353 : Tree 2205 125 := (.bad 35)
theorem node353_ok : node353.valid bad endpoint (put (put (put lower 3 1) 3 5) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0)=true := by decide +kernel

def node331 : Tree 2205 125 := .branch 5 2 node332 node353
theorem node331_ok : node331.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node332_ok,node353_ok⟩

def node354 : Tree 2205 125 := (.bad 46)
theorem node354_ok : node354.valid bad endpoint (put (put (put lower 3 1) 3 5) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0)=true := by decide +kernel

def node330 : Tree 2205 125 := .branch 10 1 node331 node354
theorem node330_ok : node330.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node331_ok,node354_ok⟩

def node355 : Tree 2205 125 := (.bad 44)
theorem node355_ok : node355.valid bad endpoint (put (put (put lower 3 1) 3 5) 9 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0)=true := by decide +kernel

def node329 : Tree 2205 125 := .branch 9 1 node330 node355
theorem node329_ok : node329.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node330_ok,node355_ok⟩

def node356 : Tree 2205 125 := (.bad 42)
theorem node356_ok : node356.valid bad endpoint (put (put (put lower 3 1) 3 5) 8 1) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2)=true := by decide +kernel

def node328 : Tree 2205 125 := .branch 8 1 node329 node356
theorem node328_ok : node328.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2)=true := Bool.and_eq_true_iff.mpr ⟨node329_ok,node356_ok⟩

def node160 : Tree 2205 125 := .branch 3 5 node161 node328
theorem node160_ok : node160.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2)=true := Bool.and_eq_true_iff.mpr ⟨node161_ok,node328_ok⟩

def node357 : Tree 2205 125 := (.branch 4 1 (.branch 6 1 (.branch 3 5 (.branch 3 3 (.branch 7 1 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 1 10 (.branch 1 9 (.branch 11 1 (.branch 1 8 (.branch 0 1 (.branch 1 7 .skip (.branch 3 2 .skip (.bad 592))) (.branch 1 4 .skip (.branch 3 2 (.branch 0 5 (.branch 1 7 .skip (.bad 593)) (.branch 1 6 .skip (.bad 595))) (.branch 0 3 (.branch 1 5 .skip (.bad 596)) (.bad 594))))) (.branch 0 1 (.branch 3 2 .skip (.bad 592)) (.bad 593))) (.bad 75)) (.bad 306)) (.bad 306)) (.bad 74)) (.bad 81)) (.bad 80)) (.bad 79)) (.bad 307)) (.bad 307)) (.bad 78)) (.bad 308))
theorem node357_ok : node357.valid bad endpoint (put (put lower 3 1) 5 3) (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1)=true := by decide +kernel

def node159 : Tree 2205 125 := .branch 5 3 node160 node357
theorem node159_ok : node159.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1)=true := Bool.and_eq_true_iff.mpr ⟨node160_ok,node357_ok⟩

def node358 : Tree 2205 125 := (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 3 5 (.branch 3 3 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 1 5 .skip (.branch 0 1 (.branch 3 2 (.branch 1 10 .skip (.bad 289)) (.branch 1 8 .skip (.bad 597))) (.branch 3 2 (.branch 1 8 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.bad 598)) (.branch 0 3 (.branch 1 6 .skip (.bad 600)) (.bad 599))))) (.bad 101)) (.bad 100)) (.bad 99)) (.bad 98)) (.bad 41)) (.bad 41)) (.bad 82)) (.bad 295)) (.bad 292))
theorem node358_ok : node358.valid bad endpoint (put (put lower 3 1) 7 2) (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0)=true := by decide +kernel

def node158 : Tree 2205 125 := .branch 7 2 node159 node358
theorem node158_ok : node158.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0)=true := Bool.and_eq_true_iff.mpr ⟨node159_ok,node358_ok⟩

def node359 : Tree 2205 125 := (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 4 2 (.branch 3 5 (.branch 3 3 (.branch 8 1 (.branch 9 1 (.branch 10 1 (.branch 1 10 (.branch 11 1 (.branch 1 9 (.branch 1 8 (.branch 4 1 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 3 2 .skip (.bad 604)))) (.branch 1 4 .skip (.branch 3 2 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 605))) (.bad 602)))) (.branch 3 2 (.branch 4 1 .skip (.bad 603)) (.bad 601))) (.branch 0 3 (.branch 3 2 (.branch 4 1 .skip (.bad 603)) (.bad 601)) .skip)) (.bad 118)) (.bad 291)) (.bad 115)) (.bad 111)) (.bad 104)) (.bad 48)) (.bad 48)) (.bad 61)) (.bad 95)) (.bad 300)) (.bad 296))
theorem node359_ok : node359.valid bad endpoint (put (put lower 3 1) 12 1) (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1)=true := by decide +kernel

def node157 : Tree 2205 125 := .branch 12 1 node158 node359
theorem node157_ok : node157.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1)=true := Bool.and_eq_true_iff.mpr ⟨node158_ok,node359_ok⟩

def node360 : Tree 2205 125 := (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 9 1 (.branch 10 1 (.branch 11 1 (.branch 12 1 (.branch 1 5 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 290)) (.branch 1 6 .skip (.bad 606)))) (.bad 104)) (.bad 103)) (.bad 108)) (.bad 107)) (.bad 93)) (.bad 83)) (.bad 69)) (.bad 53)) (.bad 43))
theorem node360_ok : node360.valid bad endpoint (put (put lower 3 1) 8 2) (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4)=true := by decide +kernel

def node156 : Tree 2205 125 := .branch 8 2 node157 node360
theorem node156_ok : node156.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4)=true := Bool.and_eq_true_iff.mpr ⟨node157_ok,node360_ok⟩

def node361 : Tree 2205 125 := (.bad 33)
theorem node361_ok : node361.valid bad endpoint (put (put lower 3 1) 4 5) (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3)=true := by decide +kernel

def node155 : Tree 2205 125 := .branch 4 5 node156 node361
theorem node155_ok : node155.valid bad endpoint (put lower 3 1) (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3)=true := Bool.and_eq_true_iff.mpr ⟨node156_ok,node361_ok⟩

def node362 : Tree 2205 125 := (.bad 36)
theorem node362_ok : node362.valid bad endpoint (put (put lower 3 1) 5 4) (put (put (put (put upper 14 0) 2 0) 13 0) 6 2)=true := by decide +kernel

def node154 : Tree 2205 125 := .branch 5 4 node155 node362
theorem node154_ok : node154.valid bad endpoint (put lower 3 1) (put (put (put (put upper 14 0) 2 0) 13 0) 6 2)=true := Bool.and_eq_true_iff.mpr ⟨node155_ok,node362_ok⟩

def node363 : Tree 2205 125 := (.bad 39)
theorem node363_ok : node363.valid bad endpoint (put (put lower 3 1) 6 3) (put (put (put upper 14 0) 2 0) 13 0)=true := by decide +kernel

def node153 : Tree 2205 125 := .branch 6 3 node154 node363
theorem node153_ok : node153.valid bad endpoint (put lower 3 1) (put (put (put upper 14 0) 2 0) 13 0)=true := Bool.and_eq_true_iff.mpr ⟨node154_ok,node363_ok⟩
end Exhaustive50
