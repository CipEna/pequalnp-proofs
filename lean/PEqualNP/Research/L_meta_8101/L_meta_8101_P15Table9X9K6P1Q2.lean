import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.Next99K6P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨6,12,12,12⟩,⟨⟨29,15,18,3,11,0,6,144,36,42,66⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,66⟩,0,0,0,0,0⟩,66⟩
theorem valid0 : Checked c0 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨10,7,3,3⟩,⟨⟨7508,4515,5418,903,2504,0,2082,59463,10008,23358,34194⟩,4383,1791,1791,466,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,34194⟩,0,0,0,0,0⟩,34194⟩
theorem valid1 : Checked c1 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨10,3,3,7⟩,⟨⟨1682,987,1080,180,602,0,360,13968,2160,5979,8139⟩,1335,801,0,267,0⟩,⟨⟨0,0,0,0,0,0,0,2592,0,2160,8139⟩,624,432,0,112,0⟩,8139⟩
theorem valid2 : Checked c2 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨10,1,3,3⟩,⟨⟨868,640,768,128,247,0,354,8061,1242,2571,4107⟩,355,213,213,0,0⟩,⟨⟨0,0,0,0,0,0,0,2304,0,1536,4107⟩,768,384,0,192,0⟩,4107⟩
theorem valid3 : Checked c3 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨8,1,7,3⟩,⟨⟨196,105,126,21,70,0,42,1008,252,294,483⟩,0,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,261,0,189,483⟩,87,36,15,18,0⟩,483⟩
theorem valid4 : Checked c4 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨12,1,3,3⟩,⟨⟨0,2415,2898,483,0,0,2898,33264,0,4926,12654⟩,792,1680,0,58,0⟩,⟨⟨0,0,0,0,0,0,0,9072,0,7728,12654⟩,3024,672,1680,336,0⟩,12654⟩
theorem valid5 : Checked c5 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨8,3,5,1⟩,⟨⟨616,330,594,66,220,0,132,3861,792,1122,1815⟩,99,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,714,0,672,1815⟩,168,42,154,0,0⟩,1815⟩
theorem valid6 : Checked c6 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c7 : Cert := ⟨⟨10,1,5,1⟩,⟨⟨1188,990,2673,198,297,0,594,13959,1782,4158,6930⟩,594,0,0,0,0⟩,⟨⟨0,0,336,84,0,0,504,4956,0,2772,6930⟩,1176,420,476,252,0⟩,6930⟩
theorem valid7 : Checked c7 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c8 : Cert := ⟨⟨12,3,1,1⟩,⟨⟨0,0,4,0,0,0,0,21,0,12,12⟩,4,1,1,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,12⟩,0,0,0,0,0⟩,12⟩
theorem valid8 : Checked c8 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c9 : Cert := ⟨⟨14,1,1,1⟩,⟨⟨0,0,3,0,0,0,0,9,0,6,6⟩,2,0,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6⟩,0,0,0,0,0⟩,6⟩
theorem valid9 : Checked c9 6 9 9 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9]
theorem checked : Table leftOver 6 9 9 1 2 1 4 4 14 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
end Cached8101.Cross.BlockBudget.Next99K6P1Q2
#print axioms Cached8101.Cross.BlockBudget.Next99K6P1Q2.checked
