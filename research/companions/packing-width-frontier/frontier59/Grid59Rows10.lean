import Grid59Definitions

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
def r1400 : Certificate := ⟨![4,6,7,1,0,1],.base (.base (.base (.weighted 3))),by decide +kernel⟩
def r1401 : Certificate := ⟨![4,7,6,3,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1402 : Certificate := ⟨![4,7,7,1,1,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1403 : Certificate := ⟨![4,7,8,0,0,1],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1404 : Certificate := ⟨![4,7,10,0,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1405 : Certificate := ⟨![5,0,4,6,1,0],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1406 : Certificate := ⟨![5,0,5,4,2,0],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1407 : Certificate := ⟨![5,0,5,5,0,1],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1408 : Certificate := ⟨![5,0,6,2,3,0],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1409 : Certificate := ⟨![5,0,6,3,1,1],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1410 : Certificate := ⟨![5,0,7,0,4,0],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1411 : Certificate := ⟨![5,0,7,1,2,1],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1412 : Certificate := ⟨![5,0,7,2,0,2],.base (.base (.base (.weighted 2))),by decide +kernel⟩
def r1413 : Certificate := ⟨![5,0,7,3,2,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1414 : Certificate := ⟨![5,1,5,6,0,0],.base (.base (.base (.mirror 2 ![5,1,5,6,0,0]))),by decide +kernel⟩
def r1415 : Certificate := ⟨![5,1,6,4,1,0],.base (.base (.base (.mirror 2 ![5,1,6,4,1,0]))),by decide +kernel⟩
def r1416 : Certificate := ⟨![5,1,7,2,2,0],.base (.base (.base (.mirror 2 ![5,1,7,2,2,0]))),by decide +kernel⟩
def r1417 : Certificate := ⟨![5,1,7,3,0,1],.base (.base (.base (.mirror 2 ![5,1,7,3,0,1]))),by decide +kernel⟩
def r1418 : Certificate := ⟨![5,1,8,0,3,0],.base (.base (.base (.mirror 2 ![5,1,8,0,3,0]))),by decide +kernel⟩
def r1419 : Certificate := ⟨![5,2,9,3,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1420 : Certificate := ⟨![5,3,7,4,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1421 : Certificate := ⟨![5,3,8,2,1,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1422 : Certificate := ⟨![5,3,9,0,2,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1423 : Certificate := ⟨![5,3,9,1,0,1],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1424 : Certificate := ⟨![5,4,5,5,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1425 : Certificate := ⟨![5,4,6,3,1,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1426 : Certificate := ⟨![5,4,7,1,2,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1427 : Certificate := ⟨![5,4,7,2,0,1],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1428 : Certificate := ⟨![5,4,8,0,1,1],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1429 : Certificate := ⟨![5,4,9,2,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1430 : Certificate := ⟨![5,4,10,0,1,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1431 : Certificate := ⟨![5,5,7,3,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1432 : Certificate := ⟨![5,5,8,1,1,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1433 : Certificate := ⟨![5,5,9,0,0,1],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1434 : Certificate := ⟨![5,5,11,0,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1435 : Certificate := ⟨![5,6,9,1,0,0],.base (.base (.base (.weighted 4))),by decide +kernel⟩
def r1436 : Certificate := ⟨![0,2,8,5,0,0],.flags 1 2 2 7,by decide +kernel⟩
def r1437 : Certificate := ⟨![0,3,6,6,0,0],.flags 1 2 3 5,by decide +kernel⟩
def r1438 : Certificate := ⟨![2,0,8,3,2,0],.flags 0 2 2 7,by decide +kernel⟩
def r1439 : Certificate := ⟨![2,2,6,6,0,0],.cross 0 1,by decide +kernel⟩
def r1440 : Certificate := ⟨![2,3,4,7,0,0],.cross 0 1,by decide +kernel⟩
def r1441 : Certificate := ⟨![2,4,2,8,0,0],.cross 0 1,by decide +kernel⟩

end
end Grid59
