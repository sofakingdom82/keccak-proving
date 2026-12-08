import Bounds50
import Boxes50Part5
namespace Exhaustive50
open CertifyProfiles50
open CountProfiles
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
def node257 : Tree 2205 125 := .branch 0 5 node258 node263
theorem node257_ok : node257.valid bad endpoint (put (put lower 3 1) 1 8) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node258_ok,node263_ok⟩

def node171 : Tree 2205 125 := .branch 1 8 node172 node257
theorem node171_ok : node171.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node172_ok,node257_ok⟩

def node264 : Tree 2205 125 := (.bad 45)
theorem node264_ok : node264.valid bad endpoint (put (put lower 3 1) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8)=true := by decide +kernel

def node170 : Tree 2205 125 := .branch 9 2 node171 node264
theorem node170_ok : node170.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 1 8)=true := Bool.and_eq_true_iff.mpr ⟨node171_ok,node264_ok⟩

def node267 : Tree 2205 125 := (.branch 3 3 (.branch 6 1 (.branch 7 1 (.branch 9 1 .skip (.branch 9 2 (.branch 5 1 .skip (.branch 0 1 (.branch 3 2 .skip (.bad 394)) (.bad 414))) (.bad 45))) (.branch 9 1 (.branch 3 2 .skip (.branch 5 1 .skip (.bad 432))) (.bad 413))) (.branch 7 1 (.branch 9 1 (.branch 3 2 .skip (.branch 5 1 .skip (.bad 422))) (.bad 412)) (.bad 431))) (.branch 9 2 (.branch 7 1 (.branch 9 1 (.branch 3 4 (.branch 6 1 .skip (.branch 0 2 (.branch 5 1 .skip (.bad 344)) (.bad 434))) (.branch 5 1 (.branch 6 1 .skip (.bad 390)) (.bad 428))) (.bad 426)) (.branch 0 1 (.branch 3 4 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 317)) (.bad 319)) (.bad 341)) (.bad 410)) (.bad 433))) (.bad 45)))
theorem node267_ok : node267.valid bad endpoint (put (put lower 3 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 0 2) 4 0)=true := by decide +kernel

def node268 : Tree 2205 125 := (.branch 3 4 (.branch 9 2 (.branch 7 1 (.branch 9 1 (.branch 4 2 (.branch 5 1 (.branch 3 2 .skip (.branch 6 1 .skip (.branch 0 1 (.branch 3 3 .skip (.bad 423)) (.bad 436)))) (.branch 3 3 (.branch 6 1 (.branch 0 2 .skip (.branch 3 2 .skip (.bad 437))) (.bad 435)) (.bad 396))) (.branch 3 3 (.branch 6 1 (.branch 5 1 .skip (.branch 0 1 (.branch 3 2 .skip (.bad 418)) (.bad 438))) (.bad 411)) (.bad 425))) (.bad 429)) (.branch 3 2 (.branch 4 2 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.bad 137)) (.bad 403)) (.bad 392)) (.bad 430)) (.bad 420))) (.bad 54)) (.bad 427))
theorem node268_ok : node268.valid bad endpoint (put (put (put lower 3 1) 1 9) 4 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 0 2)=true := by decide +kernel

def node266 : Tree 2205 125 := .branch 4 1 node267 node268
theorem node266_ok : node266.valid bad endpoint (put (put lower 3 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9) 0 2)=true := Bool.and_eq_true_iff.mpr ⟨node267_ok,node268_ok⟩

def node269 : Tree 2205 125 := .skip
theorem node269_ok : node269.valid bad endpoint (put (put (put lower 3 1) 1 9) 0 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9)=true := by decide +kernel

def node265 : Tree 2205 125 := .branch 0 3 node266 node269
theorem node265_ok : node265.valid bad endpoint (put (put lower 3 1) 1 9) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node266_ok,node269_ok⟩

def node169 : Tree 2205 125 := .branch 1 9 node170 node265
theorem node169_ok : node169.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2) 1 9)=true := Bool.and_eq_true_iff.mpr ⟨node170_ok,node265_ok⟩

def node270 : Tree 2205 125 := (.branch 0 3 (.branch 0 2 (.branch 4 1 (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 9 1 .skip (.branch 7 1 (.branch 9 2 (.branch 0 1 .skip (.branch 3 2 .skip (.bad 443))) (.bad 45)) (.bad 413))) (.branch 7 1 (.branch 9 1 .skip (.bad 412)) (.bad 431))) (.branch 9 2 (.branch 9 1 (.branch 3 2 (.branch 7 1 .skip (.branch 0 1 (.branch 6 1 .skip (.bad 321)) (.bad 444))) (.branch 6 1 (.branch 7 1 .skip (.bad 432)) (.bad 422))) (.bad 442)) (.bad 70))) (.branch 6 1 (.branch 7 1 (.branch 9 1 (.branch 5 1 .skip (.branch 0 1 (.branch 3 4 .skip (.bad 428)) (.bad 445))) (.bad 426)) (.bad 440)) (.bad 439))) (.branch 3 4 (.branch 9 2 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 9 1 (.branch 3 2 .skip (.branch 4 2 .skip (.branch 0 1 (.branch 3 3 .skip (.bad 425)) (.bad 448)))) (.bad 429)) (.branch 3 2 (.branch 4 2 (.branch 9 1 .skip (.bad 137)) (.bad 430)) (.bad 420))) (.branch 3 2 (.branch 4 2 (.branch 7 1 (.branch 9 1 .skip (.bad 325)) (.bad 403)) (.bad 411)) (.bad 447))) (.branch 3 2 (.branch 4 2 (.branch 6 1 (.branch 7 1 (.branch 9 1 .skip (.bad 324)) (.bad 392)) (.bad 435)) (.bad 441)) (.bad 446))) (.bad 54)) (.bad 427))) .skip) .skip)
theorem node270_ok : node270.valid bad endpoint (put (put lower 3 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2)=true := by decide +kernel

def node168 : Tree 2205 125 := .branch 1 10 node169 node270
theorem node168_ok : node168.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node169_ok,node270_ok⟩

def node271 : Tree 2205 125 := (.branch 7 1 (.branch 3 4 (.branch 1 10 (.branch 9 2 (.branch 5 1 (.branch 6 1 (.branch 9 1 (.branch 1 5 (.branch 1 4 .skip (.branch 0 3 .skip (.branch 3 3 .skip (.bad 455)))) (.branch 3 3 (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.branch 0 4 .skip (.branch 3 2 .skip (.bad 456))))) (.branch 3 2 (.branch 0 5 (.branch 1 9 (.branch 0 4 .skip (.branch 1 8 .skip .skip)) (.branch 0 2 .skip (.bad 457))) .skip) (.bad 450))) (.bad 449))) (.bad 58)) (.branch 3 2 (.branch 1 5 (.branch 9 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 459))) (.bad 147)) (.branch 0 1 (.branch 1 6 (.branch 9 1 .skip (.bad 147)) (.bad 454)) (.bad 458))) (.bad 452))) (.branch 3 2 (.branch 6 1 (.branch 1 5 (.branch 9 1 .skip (.bad 148)) (.branch 0 3 (.branch 1 6 (.branch 9 1 .skip (.bad 148)) (.bad 453)) (.bad 460))) (.bad 274)) (.bad 451))) (.bad 54)) (.bad 288)) (.bad 32)) (.bad 293))
theorem node271_ok : node271.valid bad endpoint (put (put lower 3 1) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3)=true := by decide +kernel

def node167 : Tree 2205 125 := .branch 4 3 node168 node271
theorem node167_ok : node167.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node168_ok,node271_ok⟩

def node272 : Tree 2205 125 := (.branch 3 3 (.branch 5 1 (.branch 6 1 (.branch 7 1 (.branch 1 10 (.branch 1 9 (.branch 1 8 (.branch 9 1 (.branch 1 7 (.branch 1 6 (.branch 0 1 .skip (.branch 3 2 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 461))) (.branch 0 3 (.branch 1 5 .skip (.bad 462)) (.branch 1 3 .skip (.bad 464))))) (.branch 0 1 (.branch 3 2 .skip (.bad 462)) (.bad 463))) (.branch 0 1 (.branch 3 2 .skip (.bad 462)) (.bad 463))) (.bad 58)) (.bad 309)) (.bad 309)) (.bad 309)) (.bad 66)) (.bad 65)) (.bad 315)) (.bad 311))
theorem node272_ok : node272.valid bad endpoint (put (put lower 3 1) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1)=true := by decide +kernel

def node166 : Tree 2205 125 := .branch 4 4 node167 node272
theorem node166_ok : node166.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node167_ok,node272_ok⟩

def node273 : Tree 2205 125 := (.branch 4 2 (.branch 7 1 (.branch 3 4 (.branch 9 2 (.branch 1 10 (.branch 4 1 (.branch 9 1 (.branch 3 2 (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 0 5 .skip (.branch 1 8 .skip .skip)) (.branch 1 5 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 469)) (.bad 472)))) (.branch 0 3 (.branch 5 1 .skip (.bad 469)) .skip))) (.branch 1 1 .skip (.branch 1 9 (.branch 5 1 (.branch 1 8 (.branch 1 7 (.branch 0 1 .skip (.branch 3 3 (.branch 0 5 .skip (.branch 1 6 .skip (.bad 474))) (.branch 0 3 (.branch 1 6 .skip (.bad 467)) (.branch 1 4 .skip (.bad 475))))) (.branch 0 1 (.branch 3 3 .skip (.bad 467)) (.bad 473))) (.branch 0 1 (.branch 3 3 .skip (.bad 467)) (.bad 473))) (.bad 471)) (.bad 466)))) (.bad 88)) (.branch 3 2 (.branch 5 1 (.branch 1 5 (.branch 9 1 .skip (.bad 88)) (.branch 1 7 (.branch 9 1 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 476))) (.bad 88)) (.bad 468))) (.bad 261)) (.bad 470))) (.branch 0 1 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 9 1 .skip (.bad 88)) (.bad 469)) (.bad 468)) (.bad 466)) (.bad 465))) (.bad 84)) (.bad 38)) (.bad 301)) (.bad 312))
theorem node273_ok : node273.valid bad endpoint (put (put lower 3 1) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1)=true := by decide +kernel

def node165 : Tree 2205 125 := .branch 6 2 node166 node273
theorem node165_ok : node165.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 5 1)=true := Bool.and_eq_true_iff.mpr ⟨node166_ok,node273_ok⟩

def node281 : Tree 2205 125 := (.branch 9 1 (.branch 3 3 (.branch 1 10 (.branch 1 1 .skip (.branch 1 9 (.branch 1 2 .skip (.branch 1 8 (.branch 3 2 (.branch 0 3 .skip (.branch 1 7 .skip (.branch 0 4 .skip (.branch 4 1 .skip (.bad 489))))) (.branch 4 1 (.branch 0 5 .skip (.branch 1 7 .skip .skip)) (.branch 1 5 .skip (.branch 0 3 (.branch 1 6 .skip (.bad 490)) (.bad 491))))) (.branch 4 1 (.branch 0 3 .skip (.branch 3 2 .skip (.bad 492))) (.bad 480)))) (.branch 0 3 (.branch 4 1 (.branch 0 1 .skip (.branch 3 2 .skip (.bad 493))) (.bad 480)) .skip))) (.branch 0 3 (.branch 3 2 (.branch 4 1 .skip (.bad 480)) (.bad 477)) .skip)) (.branch 1 1 .skip (.branch 1 6 (.branch 4 1 (.branch 3 4 (.branch 0 5 .skip (.branch 1 5 .skip (.bad 494))) (.branch 0 3 (.branch 1 5 .skip (.bad 479)) (.branch 1 3 .skip (.bad 496)))) (.bad 487)) (.branch 0 1 (.branch 1 8 (.branch 3 4 (.branch 4 1 .skip (.bad 487)) (.bad 479)) (.bad 478)) (.bad 495))))) (.bad 298))
theorem node281_ok : node281.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2) 9 1) 6 0) 7 0) 4 1)=true := by decide +kernel

def node282 : Tree 2205 125 := (.branch 3 2 (.branch 1 5 (.branch 9 1 (.branch 0 3 .skip (.branch 1 4 .skip (.bad 498))) (.bad 126)) (.branch 0 1 (.branch 1 6 (.branch 9 1 .skip (.bad 126)) (.bad 481)) (.bad 497))) (.bad 484))
theorem node282_ok : node282.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2) 9 1) 6 0) 7 0)=true := by decide +kernel

def node280 : Tree 2205 125 := .branch 4 2 node281 node282
theorem node280_ok : node280.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2) 9 1) 6 0) 7 0)=true := Bool.and_eq_true_iff.mpr ⟨node281_ok,node282_ok⟩

def node283 : Tree 2205 125 := (.branch 3 2 (.branch 4 1 (.branch 9 1 (.branch 1 5 .skip (.branch 0 1 (.branch 1 8 .skip (.bad 483)) (.branch 0 3 (.branch 1 6 .skip (.bad 500)) (.bad 499)))) (.bad 141)) (.bad 136)) (.bad 486))
theorem node283_ok : node283.valid bad endpoint (put (put (put lower 3 1) 5 2) 7 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2) 9 1) 6 0)=true := by decide +kernel

def node279 : Tree 2205 125 := .branch 7 1 node280 node283
theorem node279_ok : node279.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2) 9 1) 6 0)=true := Bool.and_eq_true_iff.mpr ⟨node280_ok,node283_ok⟩

def node284 : Tree 2205 125 := (.branch 3 2 (.branch 4 1 (.branch 7 1 (.branch 9 1 (.branch 1 5 .skip (.branch 1 6 .skip (.branch 0 3 (.branch 1 7 .skip (.bad 482)) (.bad 501)))) (.bad 129)) (.bad 142)) (.bad 488)) (.bad 485))
theorem node284_ok : node284.valid bad endpoint (put (put (put lower 3 1) 5 2) 6 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2) 9 1)=true := by decide +kernel

def node278 : Tree 2205 125 := .branch 6 1 node279 node284
theorem node278_ok : node278.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2) 9 1)=true := Bool.and_eq_true_iff.mpr ⟨node279_ok,node284_ok⟩

def node285 : Tree 2205 125 := (.bad 70)
theorem node285_ok : node285.valid bad endpoint (put (put (put lower 3 1) 5 2) 9 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2)=true := by decide +kernel

def node277 : Tree 2205 125 := .branch 9 2 node278 node285
theorem node277_ok : node277.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3) 4 2)=true := Bool.and_eq_true_iff.mpr ⟨node278_ok,node285_ok⟩

def node286 : Tree 2205 125 := (.bad 55)
theorem node286_ok : node286.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 3) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3)=true := by decide +kernel

def node276 : Tree 2205 125 := .branch 4 3 node277 node286
theorem node276_ok : node276.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1) 4 3)=true := Bool.and_eq_true_iff.mpr ⟨node277_ok,node286_ok⟩

def node287 : Tree 2205 125 := (.bad 55)
theorem node287_ok : node287.valid bad endpoint (put (put (put lower 3 1) 5 2) 4 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1)=true := by decide +kernel

def node275 : Tree 2205 125 := .branch 4 4 node276 node287
theorem node275_ok : node275.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0) 6 1)=true := Bool.and_eq_true_iff.mpr ⟨node276_ok,node287_ok⟩

def node288 : Tree 2205 125 := (.bad 72)
theorem node288_ok : node288.valid bad endpoint (put (put (put lower 3 1) 5 2) 6 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0)=true := by decide +kernel

def node274 : Tree 2205 125 := .branch 6 2 node275 node288
theorem node274_ok : node274.valid bad endpoint (put (put lower 3 1) 5 2) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node275_ok,node288_ok⟩

def node164 : Tree 2205 125 := .branch 5 2 node165 node274
theorem node164_ok : node164.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0) 11 0)=true := Bool.and_eq_true_iff.mpr ⟨node165_ok,node274_ok⟩

def node289 : Tree 2205 125 := (.branch 6 1 (.branch 4 2 (.branch 7 1 (.branch 5 2 (.branch 3 4 (.branch 9 2 (.branch 1 10 (.branch 4 1 (.branch 9 1 (.branch 5 1 (.branch 3 2 (.branch 0 3 .skip (.branch 1 9 .skip .skip)) (.branch 1 1 .skip (.branch 1 9 (.branch 0 1 (.branch 1 8 .skip (.branch 3 3 .skip (.bad 503))) (.branch 1 5 .skip (.branch 3 3 (.branch 0 5 (.branch 1 8 .skip (.bad 508)) (.branch 1 7 .skip .skip)) (.branch 0 3 (.branch 1 6 .skip (.bad 510)) (.bad 509))))) (.branch 0 1 (.branch 3 3 .skip (.bad 503)) (.bad 508))))) (.branch 3 2 (.branch 1 5 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 512))) (.branch 0 1 (.branch 1 8 .skip (.bad 505)) (.bad 511)))) (.bad 507))) (.bad 110)) (.branch 3 2 (.branch 5 1 (.branch 9 1 (.branch 1 5 .skip (.branch 1 7 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 504)) (.bad 513)))) (.bad 110)) (.bad 225)) (.bad 506))) (.branch 0 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 9 1 .skip (.bad 110)) (.bad 505)) (.bad 504)) (.bad 502)) .skip)) (.bad 110)) (.bad 47)) (.bad 75)) (.bad 303)) (.bad 314)) (.bad 299))
theorem node289_ok : node289.valid bad endpoint (put (put lower 3 1) 11 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0)=true := by decide +kernel

def node163 : Tree 2205 125 := .branch 11 1 node164 node289
theorem node163_ok : node163.valid bad endpoint (put lower 3 1) (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 10 0)=true := Bool.and_eq_true_iff.mpr ⟨node164_ok,node289_ok⟩

def node297 : Tree 2205 125 := (.branch 5 1 (.branch 6 1 (.branch 11 1 (.branch 3 3 (.branch 1 1 .skip (.branch 1 9 (.branch 4 1 (.branch 0 3 .skip (.branch 0 4 .skip (.branch 1 8 .skip .skip))) (.branch 0 1 (.branch 1 8 .skip (.branch 3 2 .skip (.bad 524))) (.branch 1 5 .skip (.branch 3 2 (.branch 0 5 (.branch 1 8 .skip (.bad 523)) (.branch 1 7 .skip .skip)) (.branch 0 3 (.branch 1 6 .skip (.bad 526)) (.bad 525)))))) (.branch 4 1 (.branch 3 2 .skip (.bad 514)) (.branch 0 1 (.branch 3 2 .skip (.bad 524)) (.bad 523))))) (.branch 1 5 (.branch 4 1 .skip (.bad 521)) (.branch 1 7 (.branch 4 1 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 527))) (.bad 521)) (.bad 515)))) (.bad 114)) (.branch 3 2 (.branch 4 1 (.branch 11 1 (.branch 1 5 .skip (.branch 1 7 (.branch 0 3 .skip (.branch 1 6 .skip (.bad 529))) (.branch 0 1 (.branch 1 8 .skip (.bad 518)) (.bad 528)))) (.bad 114)) (.bad 240)) (.bad 520))) (.branch 3 2 (.branch 4 1 (.branch 6 1 (.branch 11 1 (.branch 1 5 .skip (.branch 1 7 .skip (.branch 0 3 (.branch 1 8 .skip (.bad 517)) (.bad 530)))) (.bad 114)) (.bad 244)) (.bad 522)) (.bad 519)))
theorem node297_ok : node297.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0) 5 1) 6 1) 3 3) 1 9)=true := by decide +kernel

def node298 : Tree 2205 125 := (.branch 0 3 (.branch 3 2 (.branch 4 1 (.branch 5 1 (.branch 6 1 (.branch 11 1 .skip (.bad 114)) (.bad 518)) (.bad 517)) (.bad 516)) (.bad 514)) .skip)
theorem node298_ok : node298.valid bad endpoint (put (put (put lower 3 1) 10 1) 1 10) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0) 5 1) 6 1) 3 3)=true := by decide +kernel

def node296 : Tree 2205 125 := .branch 1 10 node297 node298
theorem node296_ok : node296.valid bad endpoint (put (put lower 3 1) 10 1) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0) 5 1) 6 1) 3 3)=true := Bool.and_eq_true_iff.mpr ⟨node297_ok,node298_ok⟩

def node299 : Tree 2205 125 := (.bad 46)
theorem node299_ok : node299.valid bad endpoint (put (put (put lower 3 1) 10 1) 3 4) (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put upper 14 0) 2 0) 13 0) 6 2) 5 3) 4 4) 8 1) 12 0) 7 1) 5 2) 3 4) 8 0) 4 1) 7 0) 9 0) 5 1) 6 1)=true := by decide +kernel
end Exhaustive50
