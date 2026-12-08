import Bounds51
import Boxes51Part3
import Boxes51Part4
import Boxes51Part6
namespace Exhaustive51
open CertifyProfiles51
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node311 : Tree 2893 209 := .branch 1 4 node312 node313
theorem node311_ok : node311.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0) 2 7) 10 0) 5 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node312_ok,node313_ok⟩

def node314 : Tree 2893 209 := (.branch 2 5 (.branch 6 1 (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 4 .skip (.bad 460)))) (.branch 2 3 (.branch 1 6 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 462))) (.branch 0 1 .skip (.bad 457))) (.branch 0 3 (.branch 1 5 (.branch 2 4 .skip (.bad 459)) (.bad 458)) (.bad 461)))) (.bad 170)) (.bad 233))
theorem node314_ok : node314.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0) 2 7) 10 0) 5 0)=true := by decide +kernel

def node310 : Tree 2893 209 := .branch 4 2 node311 node314
theorem node310_ok : node310.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0) 2 7) 10 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node311_ok,node314_ok⟩

def node315 : Tree 2893 209 := (.branch 4 2 (.branch 2 7 (.branch 4 1 (.branch 6 1 (.branch 1 2 (.branch 0 3 .skip (.branch 2 6 .skip (.bad 465))) (.branch 2 6 (.branch 1 3 .skip (.branch 2 5 (.branch 1 4 .skip (.branch 0 1 .skip (.branch 2 4 (.branch 1 6 .skip (.branch 0 3 .skip (.branch 0 4 .skip (.branch 2 3 .skip (.bad 471))))) (.branch 0 5 (.branch 1 5 .skip (.bad 470)) (.bad 469))))) (.branch 0 3 (.branch 1 4 .skip (.bad 463)) (.bad 468)))) (.branch 0 1 (.branch 1 3 .skip (.bad 466)) (.bad 467)))) (.bad 238)) (.branch 2 4 (.branch 1 6 (.branch 6 1 (.branch 0 1 .skip (.branch 2 3 (.branch 0 2 .skip (.branch 1 5 .skip (.bad 473))) (.branch 0 3 (.branch 1 5 .skip (.bad 472)) (.branch 1 3 .skip (.bad 474))))) (.bad 171)) (.bad 464)) (.bad 241))) (.bad 234)) (.bad 203))
theorem node315_ok : node315.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0) 2 7) 10 0)=true := by decide +kernel

def node309 : Tree 2893 209 := .branch 5 1 node310 node315
theorem node309_ok : node309.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0) 2 7) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node310_ok,node315_ok⟩

def node316 : Tree 2893 209 := (.bad 205)
theorem node316_ok : node316.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0) 2 7)=true := by decide +kernel

def node308 : Tree 2893 209 := .branch 10 1 node309 node316
theorem node308_ok : node308.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node309_ok,node316_ok⟩

def node317 : Tree 2893 209 := (.branch 1 4 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 0 1 (.branch 10 1 .skip (.bad 205)) (.branch 1 2 (.branch 0 5 (.branch 10 1 .skip (.bad 205)) (.bad 432)) (.bad 475))) (.bad 235)) (.bad 234)) (.bad 232)) (.bad 433))
theorem node317_ok : node317.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0)=true := by decide +kernel

def node307 : Tree 2893 209 := .branch 2 8 node308 node317
theorem node307_ok : node307.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node308_ok,node317_ok⟩

def node318 : Tree 2893 209 := (.branch 2 5 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 10 1 (.branch 1 6 (.branch 1 3 .skip (.branch 2 4 (.branch 0 3 .skip (.branch 1 5 .skip (.branch 2 3 .skip (.bad 480)))) (.branch 0 3 (.branch 1 5 .skip (.bad 478)) (.bad 479)))) (.branch 0 5 (.branch 2 3 .skip (.bad 477)) (.bad 476))) (.bad 179)) (.bad 153)) (.bad 204)) (.bad 237)) (.bad 236))
theorem node318_ok : node318.valid bad endpoint (put (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1)=true := by decide +kernel

def node306 : Tree 2893 209 := .branch 7 1 node307 node318
theorem node306_ok : node306.valid bad endpoint (put (put (put (put lower 2 1) 1 1) 2 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node307_ok,node318_ok⟩

def node218 : Tree 2893 209 := .branch 8 1 node219 node306
theorem node218_ok : node218.valid bad endpoint (put (put (put lower 2 1) 1 1) 2 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node219_ok,node306_ok⟩

def node148 : Tree 2893 209 := .branch 2 2 node149 node218
theorem node148_ok : node148.valid bad endpoint (put (put lower 2 1) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node149_ok,node218_ok⟩

def node136 : Tree 2893 209 := .branch 1 1 node137 node148
theorem node136_ok : node136.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node137_ok,node148_ok⟩

def node327 : Tree 2893 209 := (.branch 0 5 .skip (.branch 2 6 .skip (.branch 4 1 .skip (.bad 490))))
theorem node327_ok : node327.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6) 10 0) 4 1) 6 0) 1 0)=true := by decide +kernel

def node328 : Tree 2893 209 := (.branch 1 2 (.branch 0 3 .skip (.branch 2 6 .skip (.branch 4 1 .skip (.bad 491)))) (.branch 2 6 (.branch 1 3 (.branch 0 3 .skip (.branch 2 5 .skip (.branch 4 1 .skip (.bad 494)))) (.branch 0 5 (.branch 1 4 (.branch 2 5 .skip (.branch 4 1 .skip (.bad 495))) (.branch 2 2 .skip (.branch 2 5 (.branch 4 1 (.branch 0 4 .skip (.branch 1 6 .skip (.branch 2 4 .skip (.bad 497)))) (.branch 2 3 .skip (.branch 0 1 (.branch 1 6 .skip (.bad 500)) (.branch 1 6 (.branch 2 4 (.branch 0 4 .skip (.branch 1 5 .skip (.bad 501))) (.bad 498)) (.bad 500))))) (.branch 4 1 (.branch 1 6 (.branch 0 4 (.branch 0 3 .skip (.branch 1 5 .skip (.bad 503))) (.bad 496)) (.branch 0 1 .skip (.bad 502))) (.bad 495))))) (.branch 2 5 (.branch 1 5 (.branch 2 4 .skip (.branch 4 1 .skip (.bad 505))) (.branch 2 4 (.branch 2 2 .skip (.branch 4 1 .skip (.branch 1 6 (.branch 2 3 .skip (.bad 501)) (.bad 499)))) (.bad 504))) (.branch 1 4 (.branch 4 1 .skip (.bad 495)) (.bad 496))))) (.branch 1 4 (.branch 4 1 (.branch 0 5 (.branch 0 4 .skip (.branch 1 3 .skip (.row 31))) (.bad 492)) (.bad 493)) (.bad 489))))
theorem node328_ok : node328.valid bad endpoint (put (put (put lower 2 1) 5 2) 1 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6) 10 0) 4 1) 6 0)=true := by decide +kernel

def node326 : Tree 2893 209 := .branch 1 1 node327 node328
theorem node326_ok : node326.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6) 10 0) 4 1) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node327_ok,node328_ok⟩

def node329 : Tree 2893 209 := (.branch 2 2 (.branch 1 3 .skip (.branch 1 4 .skip (.branch 0 3 (.branch 1 6 .skip (.branch 4 1 .skip (.bad 507))) (.branch 4 1 .skip (.bad 509))))) (.branch 2 6 (.branch 2 5 (.branch 4 1 (.branch 1 1 .skip (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 4 .skip (.bad 512)))) (.branch 2 3 (.branch 1 6 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 514))) (.branch 0 1 .skip (.bad 510))) (.branch 0 3 (.branch 1 5 (.branch 2 4 .skip (.bad 506)) (.bad 511)) (.bad 513))))) (.bad 508)) (.bad 485)) (.bad 485)))
theorem node329_ok : node329.valid bad endpoint (put (put (put lower 2 1) 5 2) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6) 10 0) 4 1)=true := by decide +kernel

def node325 : Tree 2893 209 := .branch 6 1 node326 node329
theorem node325_ok : node325.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6) 10 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node326_ok,node329_ok⟩

def node330 : Tree 2893 209 := (.branch 2 4 (.branch 6 1 (.branch 1 1 .skip (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 3 .skip (.bad 518)))) (.branch 2 2 (.branch 1 6 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 520))) (.branch 0 1 .skip (.bad 515))) (.branch 0 3 (.branch 1 5 (.branch 2 3 .skip (.bad 517)) (.bad 516)) (.bad 519))))) (.bad 166)) (.bad 484))
theorem node330_ok : node330.valid bad endpoint (put (put (put lower 2 1) 5 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6) 10 0)=true := by decide +kernel

def node324 : Tree 2893 209 := .branch 4 2 node325 node330
theorem node324_ok : node324.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node325_ok,node330_ok⟩

def node331 : Tree 2893 209 := (.bad 200)
theorem node331_ok : node331.valid bad endpoint (put (put (put lower 2 1) 5 2) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6)=true := by decide +kernel

def node323 : Tree 2893 209 := .branch 10 1 node324 node331
theorem node323_ok : node323.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0) 2 6)=true := Bool.and_eq_true_iff.mpr ⟨node324_ok,node331_ok⟩

def node332 : Tree 2893 209 := (.branch 4 1 (.branch 6 1 (.branch 1 3 (.branch 10 1 (.branch 1 2 (.branch 0 5 .skip (.branch 1 1 .skip (.bad 522))) (.branch 0 1 .skip (.bad 521))) (.bad 200)) (.branch 0 1 (.branch 1 4 (.branch 10 1 .skip (.bad 200)) (.bad 489)) (.bad 521))) (.bad 485)) (.bad 483))
theorem node332_ok : node332.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 7) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0)=true := by decide +kernel

def node322 : Tree 2893 209 := .branch 2 7 node323 node332
theorem node322_ok : node322.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0) 8 0)=true := Bool.and_eq_true_iff.mpr ⟨node323_ok,node332_ok⟩

def node333 : Tree 2893 209 := (.branch 2 4 (.branch 4 1 (.branch 6 1 (.branch 10 1 (.branch 1 3 .skip (.branch 2 3 (.branch 0 5 (.branch 0 1 .skip (.branch 2 2 (.branch 0 2 .skip (.branch 1 6 .skip (.bad 523))) (.branch 1 5 .skip (.bad 525)))) (.branch 1 4 .skip (.branch 1 5 (.branch 2 2 .skip (.bad 526)) (.bad 524)))) (.bad 487))) (.bad 147)) (.bad 151)) (.bad 159)) (.bad 487))
theorem node333_ok : node333.valid bad endpoint (put (put (put lower 2 1) 5 2) 8 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0)=true := by decide +kernel

def node321 : Tree 2893 209 := .branch 8 1 node322 node333
theorem node321_ok : node321.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node322_ok,node333_ok⟩

def node334 : Tree 2893 209 := (.branch 2 4 (.branch 4 1 (.branch 6 1 (.branch 8 1 (.branch 10 1 (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 527))) (.branch 1 3 .skip (.branch 1 6 (.branch 0 3 (.branch 1 5 .skip (.branch 2 3 .skip (.bad 529))) (.branch 1 5 (.branch 2 3 .skip (.bad 531)) (.bad 530))) (.bad 528)))) (.bad 145)) (.bad 177)) (.bad 150)) (.bad 488)) (.bad 486))
theorem node334_ok : node334.valid bad endpoint (put (put (put lower 2 1) 5 2) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7)=true := by decide +kernel

def node320 : Tree 2893 209 := .branch 7 1 node321 node334
theorem node320_ok : node320.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0) 2 7)=true := Bool.and_eq_true_iff.mpr ⟨node321_ok,node334_ok⟩

def node335 : Tree 2893 209 := (.branch 1 1 (.branch 0 3 (.branch 4 1 (.branch 6 1 (.branch 7 1 (.branch 8 1 (.branch 10 1 .skip (.bad 200)) (.bad 487)) (.bad 486)) (.bad 485)) (.bad 483)) (.bad 481)) (.bad 482))
theorem node335_ok : node335.valid bad endpoint (put (put (put lower 2 1) 5 2) 2 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0)=true := by decide +kernel

def node319 : Tree 2893 209 := .branch 2 8 node320 node335
theorem node319_ok : node319.valid bad endpoint (put (put lower 2 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node320_ok,node335_ok⟩

def node135 : Tree 2893 209 := .branch 5 2 node136 node319
theorem node135_ok : node135.valid bad endpoint (put lower 2 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 9 0)=true := Bool.and_eq_true_iff.mpr ⟨node136_ok,node319_ok⟩

def node345 : Tree 2893 209 := (.branch 2 4 (.branch 1 6 .skip (.branch 0 3 .skip (.branch 2 3 .skip (.branch 0 4 .skip (.branch 4 1 .skip (.bad 543)))))) (.branch 2 6 (.branch 1 3 .skip (.branch 1 5 (.branch 0 1 .skip (.branch 0 2 .skip (.branch 2 5 (.branch 0 5 .skip (.branch 1 4 .skip (.branch 4 1 .skip (.bad 545)))) (.branch 4 1 .skip (.bad 544))))) (.branch 4 1 (.branch 0 3 .skip (.branch 2 5 .skip (.branch 0 4 (.branch 1 6 .skip (.bad 549)) (.bad 548)))) (.branch 0 1 (.branch 2 5 .skip (.bad 546)) (.bad 547))))) (.branch 1 3 (.branch 0 3 .skip (.branch 1 1 .skip (.branch 4 1 .skip (.bad 552)))) (.branch 1 5 (.branch 4 1 (.branch 0 5 (.branch 0 4 .skip (.branch 1 4 .skip (.row 32))) (.bad 550)) (.bad 551)) (.bad 542)))))
theorem node345_ok : node345.valid bad endpoint (put (put lower 2 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6) 10 0) 5 0) 4 1) 6 0)=true := by decide +kernel

def node346 : Tree 2893 209 := (.branch 2 2 (.branch 0 3 .skip (.branch 1 6 (.branch 1 5 .skip (.branch 4 1 .skip (.bad 556))) (.branch 4 1 .skip (.bad 555)))) (.branch 2 6 (.branch 2 5 (.branch 4 1 (.branch 2 3 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 557))) (.branch 1 3 .skip (.branch 1 6 (.branch 0 3 (.branch 1 5 .skip (.branch 2 4 .skip (.bad 553))) (.branch 1 5 (.branch 2 4 .skip (.bad 560)) (.bad 559))) (.bad 558)))) (.bad 554)) (.bad 537)) (.bad 537)))
theorem node346_ok : node346.valid bad endpoint (put (put (put lower 2 1) 9 1) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6) 10 0) 5 0) 4 1)=true := by decide +kernel

def node344 : Tree 2893 209 := .branch 6 1 node345 node346
theorem node344_ok : node344.valid bad endpoint (put (put lower 2 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6) 10 0) 5 0) 4 1)=true := Bool.and_eq_true_iff.mpr ⟨node345_ok,node346_ok⟩

def node347 : Tree 2893 209 := (.branch 2 4 (.branch 6 1 (.branch 2 2 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 561))) (.branch 1 3 .skip (.branch 1 6 (.branch 0 3 (.branch 1 5 .skip (.branch 2 3 .skip (.bad 563))) (.branch 1 5 (.branch 2 3 .skip (.bad 565)) (.bad 564))) (.bad 562)))) (.bad 168)) (.bad 534))
theorem node347_ok : node347.valid bad endpoint (put (put (put lower 2 1) 9 1) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6) 10 0) 5 0)=true := by decide +kernel

def node343 : Tree 2893 209 := .branch 4 2 node344 node347
theorem node343_ok : node343.valid bad endpoint (put (put lower 2 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6) 10 0) 5 0)=true := Bool.and_eq_true_iff.mpr ⟨node344_ok,node347_ok⟩

def node348 : Tree 2893 209 := (.branch 4 2 (.branch 2 6 (.branch 6 1 (.branch 2 3 (.branch 1 3 .skip (.branch 1 4 .skip (.branch 0 1 .skip (.branch 1 5 (.branch 0 5 .skip (.branch 2 2 .skip (.branch 4 1 .skip (.bad 569)))) (.branch 4 1 .skip (.branch 1 6 (.branch 2 2 .skip (.bad 570)) (.branch 0 2 (.branch 2 2 .skip (.bad 572)) (.bad 571)))))))) (.branch 4 1 (.branch 1 1 .skip (.branch 1 4 (.branch 0 3 .skip (.branch 1 2 .skip (.branch 2 5 .skip (.bad 574)))) (.branch 2 4 (.branch 1 6 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 576))) (.branch 0 1 .skip (.bad 573))) (.branch 0 3 (.branch 1 5 (.branch 2 5 .skip (.bad 568)) (.bad 566)) (.bad 575))))) (.bad 567))) (.bad 541)) (.bad 535)) (.bad 167))
theorem node348_ok : node348.valid bad endpoint (put (put (put lower 2 1) 9 1) 5 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6) 10 0)=true := by decide +kernel

def node342 : Tree 2893 209 := .branch 5 1 node343 node348
theorem node342_ok : node342.valid bad endpoint (put (put lower 2 1) 9 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node343_ok,node348_ok⟩

def node349 : Tree 2893 209 := (.bad 201)
theorem node349_ok : node349.valid bad endpoint (put (put (put lower 2 1) 9 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 15 0) 14 0) 3 0) 9 1) 12 0) 13 0) 8 1) 6 1) 11 0) 5 3) 4 2) 5 2) 2 12) 7 1) 2 11) 2 10) 1 9) 1 8) 2 9) 2 8) 1 7) 1 6) 5 1) 7 0) 8 0) 2 7) 2 6)=true := by decide +kernel
end Exhaustive51
