import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 3000] fastGuard Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
def tab4L (j:Fin 120):List Entry:=(#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨5,770,770⟩,⟨5,770,768⟩,⟨7,290,290⟩,⟨8,162,162⟩,⟨8,162,160⟩],[⟨4,770,770⟩,⟨4,770,768⟩,⟨6,530,530⟩,⟨8,82,82⟩,⟨8,82,80⟩],[⟨5,530,530⟩,⟨7,50,50⟩],[⟨4,290,290⟩,⟨6,50,50⟩],[⟨4,162,162⟩,⟨4,162,160⟩,⟨5,82,82⟩,⟨5,82,80⟩],[],[⟨3,770,770⟩,⟨3,770,768⟩,⟨8,14,14⟩,⟨8,14,12⟩],[],[⟨3,290,290⟩],[⟨3,162,162⟩,⟨3,162,160⟩,⟨5,14,14⟩,⟨5,14,12⟩],[],[⟨3,530,530⟩],[],[⟨3,82,82⟩,⟨3,82,80⟩,⟨4,14,14⟩,⟨4,14,12⟩],[],[⟨3,50,50⟩],[],[],[],[],[],[],[],[],[],[],[],[],[⟨5,769,769⟩,⟨5,769,768⟩,⟨7,289,289⟩,⟨8,161,161⟩,⟨8,161,160⟩],[⟨4,769,769⟩,⟨4,769,768⟩,⟨6,529,529⟩,⟨8,81,81⟩,⟨8,81,80⟩],[⟨5,529,529⟩,⟨7,49,49⟩],[⟨4,289,289⟩,⟨6,49,49⟩],[⟨4,161,161⟩,⟨4,161,160⟩,⟨5,81,81⟩,⟨5,81,80⟩],[],[⟨3,769,769⟩,⟨3,769,768⟩,⟨8,13,13⟩,⟨8,13,12⟩],[],[⟨3,289,289⟩],[⟨3,161,161⟩,⟨3,161,160⟩,⟨5,13,13⟩,⟨5,13,12⟩],[],[⟨3,529,529⟩],[],[⟨3,81,81⟩,⟨3,81,80⟩,⟨4,13,13⟩,⟨4,13,12⟩],[],[⟨3,49,49⟩],[],[],[],[],[],[],[],[],[],[],[],[⟨8,7,7⟩],[],[],[⟨5,7,7⟩],[],[],[],[⟨4,7,7⟩],[],[],[],[],[],[],[],[⟨0,770,770⟩,⟨0,770,768⟩,⟨1,769,769⟩,⟨1,769,768⟩,⟨6,515,515⟩,⟨7,259,259⟩,⟨8,3,3⟩,⟨8,3,2⟩,⟨8,3,1⟩,⟨8,3,0⟩],[⟨5,515,515⟩,⟨7,35,35⟩],[⟨0,290,290⟩,⟨1,289,289⟩,⟨5,259,259⟩,⟨6,35,35⟩,⟨8,35,35⟩],[⟨0,162,162⟩,⟨0,162,160⟩,⟨1,161,161⟩,⟨1,161,160⟩,⟨5,3,3⟩,⟨5,3,2⟩,⟨5,3,1⟩,⟨5,3,0⟩,⟨7,35,35⟩],[],[⟨0,530,530⟩,⟨1,529,529⟩,⟨4,515,515⟩,⟨7,19,19⟩,⟨8,19,19⟩],[⟨4,259,259⟩,⟨6,19,19⟩],[⟨0,82,82⟩,⟨0,82,80⟩,⟨1,81,81⟩,⟨1,81,80⟩,⟨4,3,3⟩,⟨4,3,2⟩,⟨4,3,1⟩,⟨4,3,0⟩,⟨6,19,19⟩],[],[⟨0,50,50⟩,⟨1,49,49⟩,⟨4,35,35⟩,⟨5,19,19⟩],[⟨5,19,19⟩],[],[⟨4,35,35⟩],[],[],[⟨3,515,515⟩],[⟨3,259,259⟩],[⟨0,14,14⟩,⟨0,14,12⟩,⟨1,13,13⟩,⟨1,13,12⟩,⟨2,7,7⟩,⟨3,3,3⟩,⟨3,3,2⟩,⟨3,3,1⟩,⟨3,3,0⟩],[],[⟨3,35,35⟩],[],[],[⟨3,35,35⟩],[],[],[⟨3,19,19⟩],[⟨3,19,19⟩],[],[],[],[],[],[],[],[]]:Array (List Entry))[j.val]!
theorem guard4Lv0 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨0+j.val,by omega⟩)) (tab4L ⟨0+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv8 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨8+j.val,by omega⟩)) (tab4L ⟨8+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv16 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨16+j.val,by omega⟩)) (tab4L ⟨16+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv24 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨24+j.val,by omega⟩)) (tab4L ⟨24+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv32 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨32+j.val,by omega⟩)) (tab4L ⟨32+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv40 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨40+j.val,by omega⟩)) (tab4L ⟨40+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv48 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨48+j.val,by omega⟩)) (tab4L ⟨48+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv56 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨56+j.val,by omega⟩)) (tab4L ⟨56+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv64 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨64+j.val,by omega⟩)) (tab4L ⟨64+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv72 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨72+j.val,by omega⟩)) (tab4L ⟨72+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv80 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨80+j.val,by omega⟩)) (tab4L ⟨80+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv88 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨88+j.val,by omega⟩)) (tab4L ⟨88+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv96 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨96+j.val,by omega⟩)) (tab4L ⟨96+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv104 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨104+j.val,by omega⟩)) (tab4L ⟨104+j.val,by omega⟩):=by decide +kernel
theorem guard4Lv112 : ∀j:Fin 8,Guard (oriented 4 false) (mask (m3 ⟨112+j.val,by omega⟩)) (tab4L ⟨112+j.val,by omega⟩):=by decide +kernel
theorem guard4L (j:Fin 120):Guard (oriented 4 false) (mask (m3 j)) (tab4L j):=by
  have use {a b:Fin 120} (v:Guard (oriented 4 false) (mask (m3 a)) (tab4L a)) (h:a.val=b.val):Guard (oriented 4 false) (mask (m3 b)) (tab4L b):=Fin.ext h ▸ v
  by_cases h0:j.val<8
  · exact use (guard4Lv0 ⟨j.val-0,by omega⟩) (by change 0+(j.val-0)=j.val;omega)
  by_cases h8:j.val<16
  · exact use (guard4Lv8 ⟨j.val-8,by omega⟩) (by change 8+(j.val-8)=j.val;omega)
  by_cases h16:j.val<24
  · exact use (guard4Lv16 ⟨j.val-16,by omega⟩) (by change 16+(j.val-16)=j.val;omega)
  by_cases h24:j.val<32
  · exact use (guard4Lv24 ⟨j.val-24,by omega⟩) (by change 24+(j.val-24)=j.val;omega)
  by_cases h32:j.val<40
  · exact use (guard4Lv32 ⟨j.val-32,by omega⟩) (by change 32+(j.val-32)=j.val;omega)
  by_cases h40:j.val<48
  · exact use (guard4Lv40 ⟨j.val-40,by omega⟩) (by change 40+(j.val-40)=j.val;omega)
  by_cases h48:j.val<56
  · exact use (guard4Lv48 ⟨j.val-48,by omega⟩) (by change 48+(j.val-48)=j.val;omega)
  by_cases h56:j.val<64
  · exact use (guard4Lv56 ⟨j.val-56,by omega⟩) (by change 56+(j.val-56)=j.val;omega)
  by_cases h64:j.val<72
  · exact use (guard4Lv64 ⟨j.val-64,by omega⟩) (by change 64+(j.val-64)=j.val;omega)
  by_cases h72:j.val<80
  · exact use (guard4Lv72 ⟨j.val-72,by omega⟩) (by change 72+(j.val-72)=j.val;omega)
  by_cases h80:j.val<88
  · exact use (guard4Lv80 ⟨j.val-80,by omega⟩) (by change 80+(j.val-80)=j.val;omega)
  by_cases h88:j.val<96
  · exact use (guard4Lv88 ⟨j.val-88,by omega⟩) (by change 88+(j.val-88)=j.val;omega)
  by_cases h96:j.val<104
  · exact use (guard4Lv96 ⟨j.val-96,by omega⟩) (by change 96+(j.val-96)=j.val;omega)
  by_cases h104:j.val<112
  · exact use (guard4Lv104 ⟨j.val-104,by omega⟩) (by change 104+(j.val-104)=j.val;omega)
  exact use (guard4Lv112 ⟨j.val-112,by omega⟩) (by change 112+(j.val-112)=j.val;omega)
end Cached8101.Cross.Hall
