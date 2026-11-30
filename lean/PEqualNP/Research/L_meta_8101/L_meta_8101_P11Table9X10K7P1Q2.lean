import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.T910K7P1Q2
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨6,8,12,8⟩,⟨⟨504,249,294,42,252,0,84,2352,504,594,930⟩,3,3,0,0,0⟩,⟨⟨288,23,79,15,168,0,18,707,288,336,930⟩,33,33,0,0,0⟩,930⟩
theorem valid0 : Checked c0 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c1 : Cert := ⟨⟨10,7,3,3⟩,⟨⟨612,810,952,136,204,0,544,7616,816,1094,2732⟩,3,6,0,0,0⟩,⟨⟨1053,72,432,81,405,135,162,2916,1296,1638,2732⟩,90,0,120,0,60⟩,2732⟩
theorem valid1 : Checked c1 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c2 : Cert := ⟨⟨12,1,3,3⟩,⟨⟨41125,55146,64337,9191,13552,0,36764,555562,55146,81312,199857⟩,3892,5838,0,0,0⟩,⟨⟨37148,0,27703,4125,10910,1668,11631,235263,52476,118545,199857⟩,34218,21234,0,10617,0⟩,199857⟩
theorem valid2 : Checked c2 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c3 : Cert := ⟨⟨10,3,3,7⟩,⟨⟨3052,1117,2289,327,1090,0,654,22890,3924,6540,10464⟩,981,1499,0,0,0⟩,⟨⟨1806,0,918,144,654,104,288,7182,2304,3924,10464⟩,666,594,0,186,0⟩,10464⟩
theorem valid3 : Checked c3 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c4 : Cert := ⟨⟨10,3,7,3⟩,⟨⟨55541,40482,47229,6747,22148,0,18220,377832,66786,80280,134940⟩,0,0,0,0,0⟩,⟨⟨23960,0,19875,4770,9110,0,23490,147960,29700,54660,134940⟩,7710,5580,2925,1860,0⟩,134940⟩
theorem valid4 : Checked c4 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c5 : Cert := ⟨⟨12,3,1,1⟩,⟨⟨0,96,294,42,0,0,294,2352,0,870,1374⟩,388,156,0,105,0⟩,⟨⟨144,0,48,12,48,0,24,720,192,504,1374⟩,108,0,144,0,0⟩,1374⟩
theorem valid5 : Checked c5 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def c6 : Cert := ⟨⟨14,1,1,1⟩,⟨⟨0,0,23478,3354,0,0,23478,187824,0,36894,90558⟩,11180,20124,0,1677,0⟩,⟨⟨528,0,7524,1848,132,132,12672,90624,792,53664,90558⟩,16568,0,15292,594,0⟩,90558⟩
theorem valid6 : Checked c6 7 9 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0,c1,c2,c3,c4,c5,c6]
theorem checked : Table leftOver 7 9 10 1 2 2 4 4 14 := by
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
end Cached8101.Cross.BlockBudget.T910K7P1Q2
#print axioms Cached8101.Cross.BlockBudget.T910K7P1Q2.checked
