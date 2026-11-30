import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T1010K9P3Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨11,3,3,2⟩,⟨⟨833,119,272,68,323,68,136,2346,1020,1156,1700⟩,0,0,0,0,0⟩,⟨⟨392,56,128,32,152,32,64,1104,480,544,1700⟩,0,0,0,0,0⟩,1700⟩
theorem valid0 : Checked c0 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨13,1,1,3⟩,⟨⟨205390,4330,179274,17480,74290,13214,34960,550764,262200,297312,942609⟩,88,48,0,24,0⟩,⟨⟨436677,5736,390174,37164,157947,37116,74328,1183464,557460,645297,942609⟩,7821,4266,0,2133,0⟩,942609⟩
theorem valid1 : Checked c1 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨13,1,3,1⟩,⟨⟨16853,0,14064,1422,6188,2133,2844,45660,21330,25752,45624⟩,789,0,3156,0,789⟩,⟨⟨9384,0,7452,1656,3726,0,7820,49680,11316,19872,45624⟩,3036,1656,0,828,0⟩,45624⟩
theorem valid2 : Checked c2 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨13,3,1,1⟩,⟨⟨9384,0,7452,1656,3726,0,7820,49680,11316,19872,45624⟩,3036,1656,0,828,0⟩,⟨⟨16853,0,14064,1422,6188,2133,2844,45660,21330,25752,45624⟩,789,0,3156,0,789⟩,45624⟩
theorem valid3 : Checked c3 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨14,0,1,1⟩,⟨⟨280,0,264,24,100,0,48,744,360,408,1428⟩,0,0,0,0,0⟩,⟨⟨221,102,408,51,68,153,255,1938,306,1020,1428⟩,510,0,0,204,0⟩,1428⟩
theorem valid4 : Checked c4 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨14,1,0,0⟩,⟨⟨0,24,390,42,0,0,378,1350,0,714,1050⟩,498,0,0,183,0⟩,⟨⟨112,0,336,0,56,0,0,336,112,336,1050⟩,112,0,0,0,0⟩,1050⟩
theorem valid5 : Checked c5 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨15,0,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,6⟩,0,0,0,0,0⟩,⟨⟨0,0,6,0,0,0,0,6,0,6,6⟩,4,0,0,1,0⟩,6⟩
theorem valid6 : Checked c6 9 10 10 3 3 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6]
theorem checked : Table leftOver 9 10 10 3 3 1 3 3 15 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
end Cached8101.Cross.BlockBudget.T1010K9P3Q3
#print axioms Cached8101.Cross.BlockBudget.T1010K9P3Q3.checked
