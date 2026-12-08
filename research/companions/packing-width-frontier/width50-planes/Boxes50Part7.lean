import Bounds50
import Boxes50Part6
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node295 : Tree 2205 125 := .branch 3 4 node296 node299
theorem node295_ok : node295.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0) 5 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node296_ok,node299_ok⟩

def node300 : Tree 2205 125 := (.bad 89)
theorem node300_ok : node300.valid bad endpoint (put (put (put lower 3 1) 10 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0) 5 1)=true := by decide +kernel

def node294 : Tree 2205 125 := .branch 6 2 node295 node300
theorem node294_ok : node294.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node295_ok,node300_ok⟩

def node301 : Tree 2205 125 := (.bad 74)
theorem node301_ok : node301.valid bad endpoint (put (put (put lower 3 1) 10 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0)=true := by decide +kernel

def node293 : Tree 2205 125 := .branch 5 2 node294 node301
theorem node293_ok : node293.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node294_ok,node301_ok⟩

def node302 : Tree 2205 125 := (.bad 109)
theorem node302_ok : node302.valid bad endpoint (put (put (put lower 3 1) 10 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0)=true := by decide +kernel

def node292 : Tree 2205 125 := .branch 9 1 node293 node302
theorem node292_ok : node292.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node293_ok,node302_ok⟩

def node303 : Tree 2205 125 := (.bad 302)
theorem node303_ok : node303.valid bad endpoint (put (put (put lower 3 1) 10 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1)=true := by decide +kernel

def node291 : Tree 2205 125 := .branch 7 1 node292 node303
theorem node291_ok : node291.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node292_ok,node303_ok⟩

def node304 : Tree 2205 125 := (.bad 313)
theorem node304_ok : node304.valid bad endpoint (put (put (put lower 3 1) 10 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0)=true := by decide +kernel

def node290 : Tree 2205 125 := .branch 4 2 node291 node304
theorem node290_ok : node290.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node291_ok,node304_ok⟩

def node162 : Tree 2205 125 := .branch 10 1 node163 node290
theorem node162_ok : node162.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node163_ok,node290_ok⟩

def node316 : Tree 2205 125 := (.branch 5 1 (.branch 1 10 (.branch 6 1 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 1 .skip (.branch 1 9 (.branch 0 1 (.branch 1 8 .skip (.branch 3 2 .skip (.bad 546))) (.branch 1 5 .skip (.branch 3 2 (.branch 0 5 (.branch 1 8 .skip (.bad 545)) (.branch 1 7 .skip .skip)) (.branch 0 3 (.branch 1 6 .skip (.bad 548)) (.bad 547))))) (.branch 0 1 (.branch 3 2 .skip (.bad 546)) (.bad 545))))) (.branch 0 3 (.branch 0 2 (.branch 6 1 .skip (.bad 535)) .skip) .skip)) (.branch 6 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 3 2 (.branch 1 8 .skip (.branch 1 9 (.branch 0 3 .skip (.branch 0 4 .skip .skip)) (.bad 534))) (.branch 0 3 (.branch 1 7 .skip (.bad 549)) (.bad 550))))) (.bad 544)))
theorem node316_ok : node316.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0) 4 1) 11 0) 3 2) 4 0)=true := by decide +kernel

def node317 : Tree 2205 125 := (.branch 6 1 (.branch 3 2 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 553)) (.bad 555)))) (.branch 0 3 (.branch 5 1 .skip (.bad 553)) .skip))) (.branch 0 1 (.branch 5 1 .skip (.bad 553)) (.bad 551))) (.branch 5 1 (.branch 1 1 .skip (.branch 1 6 .skip (.branch 1 7 (.branch 0 5 .skip (.bad 556)) (.branch 0 1 (.branch 1 9 .skip (.bad 552)) (.bad 557))))) (.bad 554))) (.bad 542))
theorem node317_ok : node317.valid bad endpoint (put (put (put lower 3 1) 8 1) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0) 4 1) 11 0) 3 2)=true := by decide +kernel

def node315 : Tree 2205 125 := .branch 4 1 node316 node317
theorem node315_ok : node315.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0) 4 1) 11 0) 3 2)=true := Bool.and_eq_true_iff.mpr ⟨node316_ok,node317_ok⟩

def node318 : Tree 2205 125 := (.branch 5 1 (.branch 1 10 (.branch 1 9 (.branch 1 8 (.branch 6 1 (.branch 3 4 (.branch 4 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 7 .skip (.bad 559)))) (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 558)) (.bad 560)))) (.branch 4 1 (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 532)) (.branch 1 5 .skip (.bad 561)))) (.bad 541))) (.bad 540)) (.bad 531)) (.bad 531)) (.bad 531)) (.bad 539))
theorem node318_ok : node318.valid bad endpoint (put (put (put lower 3 1) 8 1) 3 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0) 4 1) 11 0)=true := by decide +kernel

def node314 : Tree 2205 125 := .branch 3 3 node315 node318
theorem node314_ok : node314.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0) 4 1) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node315_ok,node318_ok⟩

def node319 : Tree 2205 125 := (.bad 103)
theorem node319_ok : node319.valid bad endpoint (put (put (put lower 3 1) 8 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0) 4 1)=true := by decide +kernel

def node313 : Tree 2205 125 := .branch 11 1 node314 node319
theorem node313_ok : node313.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node314_ok,node319_ok⟩

def node320 : Tree 2205 125 := (.branch 3 2 (.branch 5 1 (.branch 6 1 (.branch 11 1 (.branch 1 5 .skip (.branch 1 6 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 533)) (.bad 562)))) (.bad 103)) (.bad 131)) (.bad 130)) (.bad 537))
theorem node320_ok : node320.valid bad endpoint (put (put (put lower 3 1) 8 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0)=true := by decide +kernel

def node312 : Tree 2205 125 := .branch 4 2 node313 node320
theorem node312_ok : node312.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node313_ok,node320_ok⟩

def node321 : Tree 2205 125 := (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 11 1 (.branch 1 5 .skip (.branch 1 8 (.branch 0 3 .skip (.branch 1 7 .skip (.bad 563))) (.bad 536))) (.bad 103)) (.bad 143)) (.bad 140)) (.bad 543)) (.bad 538))
theorem node321_ok : node321.valid bad endpoint (put (put (put lower 3 1) 8 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2)=true := by decide +kernel

def node311 : Tree 2205 125 := .branch 7 1 node312 node321
theorem node311_ok : node311.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node312_ok,node321_ok⟩

def node322 : Tree 2205 125 := (.bad 294)
theorem node322_ok : node322.valid bad endpoint (put (put (put lower 3 1) 8 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3)=true := by decide +kernel

def node310 : Tree 2205 125 := .branch 4 3 node311 node322
theorem node310_ok : node310.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node311_ok,node322_ok⟩

def node323 : Tree 2205 125 := (.bad 67)
theorem node323_ok : node323.valid bad endpoint (put (put (put lower 3 1) 8 1) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1)=true := by decide +kernel

def node309 : Tree 2205 125 := .branch 4 4 node310 node323
theorem node309_ok : node309.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node310_ok,node323_ok⟩

def node324 : Tree 2205 125 := (.bad 87)
theorem node324_ok : node324.valid bad endpoint (put (put (put lower 3 1) 8 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1)=true := by decide +kernel

def node308 : Tree 2205 125 := .branch 6 2 node309 node324
theorem node308_ok : node308.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node309_ok,node324_ok⟩

def node325 : Tree 2205 125 := (.bad 297)
theorem node325_ok : node325.valid bad endpoint (put (put (put lower 3 1) 8 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0)=true := by decide +kernel

def node307 : Tree 2205 125 := .branch 5 2 node308 node325
theorem node307_ok : node307.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node308_ok,node325_ok⟩

def node326 : Tree 2205 125 := (.bad 305)
theorem node326_ok : node326.valid bad endpoint (put (put (put lower 3 1) 8 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0)=true := by decide +kernel

def node306 : Tree 2205 125 := .branch 10 1 node307 node326
theorem node306_ok : node306.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node307_ok,node326_ok⟩

def node327 : Tree 2205 125 := (.bad 304)
theorem node327_ok : node327.valid bad endpoint (put (put (put lower 3 1) 8 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4)=true := by decide +kernel

def node305 : Tree 2205 125 := .branch 9 1 node306 node327
theorem node305_ok : node305.valid bad endpoint (put (put lower 3 1) 8 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4)=true := Bool.and_eq_true_iff.mpr ⟨node306_ok,node327_ok⟩

def node161 : Tree 2205 125 := .branch 8 1 node162 node305
theorem node161_ok : node161.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4)=true := Bool.and_eq_true_iff.mpr ⟨node162_ok,node305_ok⟩

def node342 : Tree 2205 125 := (.branch 3 7 (.branch 4 1 (.branch 1 1 .skip (.branch 1 7 (.branch 0 3 (.branch 1 4 .skip (.branch 3 6 (.branch 1 6 .skip (.branch 0 1 .skip (.branch 5 1 .skip (.bad 576)))) (.branch 5 1 .skip (.bad 575)))) (.branch 3 6 (.branch 1 4 .skip (.branch 5 1 .skip (.branch 0 4 (.branch 1 5 .skip (.bad 576)) (.bad 578)))) (.branch 5 1 (.branch 1 6 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 580))) (.bad 577)) (.branch 1 2 .skip (.bad 579))))) (.branch 0 5 (.branch 3 6 (.branch 5 1 .skip (.bad 572)) (.branch 0 1 (.branch 5 1 .skip (.bad 575)) (.bad 581))) .skip))) (.branch 1 7 (.branch 5 1 (.branch 1 3 .skip (.branch 3 6 (.branch 1 5 .skip (.branch 1 6 (.branch 0 3 .skip (.branch 0 4 .skip (.bad 584))) (.bad 569))) (.branch 0 3 (.branch 1 4 .skip (.bad 582)) (.bad 583)))) (.bad 570)) (.bad 569))) (.branch 4 1 (.branch 1 4 (.branch 5 1 (.branch 3 8 (.branch 0 5 .skip (.branch 1 3 .skip (.bad 586))) (.branch 0 3 (.branch 1 3 .skip (.bad 3)) (.branch 1 1 .skip (.bad 587)))) (.bad 34)) (.branch 0 1 (.branch 1 6 (.branch 3 8 (.branch 5 1 .skip (.bad 34)) (.bad 3)) (.bad 568)) (.bad 585))) (.bad 31)))
theorem node342_ok : node342.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0) 1 8) 4 1) 1 7) 11 0)=true := by decide +kernel

def node343 : Tree 2205 125 := (.bad 47)
theorem node343_ok : node343.valid bad endpoint (put (put (put lower 3 1) 3 5) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0) 1 8) 4 1) 1 7)=true := by decide +kernel

def node341 : Tree 2205 125 := .branch 11 1 node342 node343
theorem node341_ok : node341.valid bad endpoint (put (put lower 3 1) 3 5) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0) 1 8) 4 1) 1 7)=true := Bool.and_eq_true_iff.mpr ⟨node342_ok,node343_ok⟩

def node344 : Tree 2205 125 := (.branch 0 3 (.branch 3 6 (.branch 4 1 (.branch 5 1 (.branch 11 1 .skip (.bad 47)) (.bad 572)) (.bad 569)) (.bad 567)) (.bad 574))
theorem node344_ok : node344.valid bad endpoint (put (put (put lower 3 1) 3 5) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 8 0) 9 0) 10 0) 5 1) 6 1) 4 3) 4 2) 1 9) 6 0) 7 0) 1 8) 4 1)=true := by decide +kernel
end Exhaustive50
