import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 3000] fastGuard Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
def tab7L (j:Fin 120):List Entry:=(#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]:Array (List Entry))[j.val]!
theorem guard7Lv0 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨0+j.val,by omega⟩)) (tab7L ⟨0+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv8 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨8+j.val,by omega⟩)) (tab7L ⟨8+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv16 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨16+j.val,by omega⟩)) (tab7L ⟨16+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv24 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨24+j.val,by omega⟩)) (tab7L ⟨24+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv32 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨32+j.val,by omega⟩)) (tab7L ⟨32+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv40 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨40+j.val,by omega⟩)) (tab7L ⟨40+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv48 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨48+j.val,by omega⟩)) (tab7L ⟨48+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv56 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨56+j.val,by omega⟩)) (tab7L ⟨56+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv64 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨64+j.val,by omega⟩)) (tab7L ⟨64+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv72 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨72+j.val,by omega⟩)) (tab7L ⟨72+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv80 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨80+j.val,by omega⟩)) (tab7L ⟨80+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv88 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨88+j.val,by omega⟩)) (tab7L ⟨88+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv96 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨96+j.val,by omega⟩)) (tab7L ⟨96+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv104 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨104+j.val,by omega⟩)) (tab7L ⟨104+j.val,by omega⟩):=by decide +kernel
theorem guard7Lv112 : ∀j:Fin 8,Guard (oriented 7 false) (mask (m3 ⟨112+j.val,by omega⟩)) (tab7L ⟨112+j.val,by omega⟩):=by decide +kernel
theorem guard7L (j:Fin 120):Guard (oriented 7 false) (mask (m3 j)) (tab7L j):=by
  have use {a b:Fin 120} (v:Guard (oriented 7 false) (mask (m3 a)) (tab7L a)) (h:a.val=b.val):Guard (oriented 7 false) (mask (m3 b)) (tab7L b):=Fin.ext h ▸ v
  by_cases h0:j.val<8
  · exact use (guard7Lv0 ⟨j.val-0,by omega⟩) (by change 0+(j.val-0)=j.val;omega)
  by_cases h8:j.val<16
  · exact use (guard7Lv8 ⟨j.val-8,by omega⟩) (by change 8+(j.val-8)=j.val;omega)
  by_cases h16:j.val<24
  · exact use (guard7Lv16 ⟨j.val-16,by omega⟩) (by change 16+(j.val-16)=j.val;omega)
  by_cases h24:j.val<32
  · exact use (guard7Lv24 ⟨j.val-24,by omega⟩) (by change 24+(j.val-24)=j.val;omega)
  by_cases h32:j.val<40
  · exact use (guard7Lv32 ⟨j.val-32,by omega⟩) (by change 32+(j.val-32)=j.val;omega)
  by_cases h40:j.val<48
  · exact use (guard7Lv40 ⟨j.val-40,by omega⟩) (by change 40+(j.val-40)=j.val;omega)
  by_cases h48:j.val<56
  · exact use (guard7Lv48 ⟨j.val-48,by omega⟩) (by change 48+(j.val-48)=j.val;omega)
  by_cases h56:j.val<64
  · exact use (guard7Lv56 ⟨j.val-56,by omega⟩) (by change 56+(j.val-56)=j.val;omega)
  by_cases h64:j.val<72
  · exact use (guard7Lv64 ⟨j.val-64,by omega⟩) (by change 64+(j.val-64)=j.val;omega)
  by_cases h72:j.val<80
  · exact use (guard7Lv72 ⟨j.val-72,by omega⟩) (by change 72+(j.val-72)=j.val;omega)
  by_cases h80:j.val<88
  · exact use (guard7Lv80 ⟨j.val-80,by omega⟩) (by change 80+(j.val-80)=j.val;omega)
  by_cases h88:j.val<96
  · exact use (guard7Lv88 ⟨j.val-88,by omega⟩) (by change 88+(j.val-88)=j.val;omega)
  by_cases h96:j.val<104
  · exact use (guard7Lv96 ⟨j.val-96,by omega⟩) (by change 96+(j.val-96)=j.val;omega)
  by_cases h104:j.val<112
  · exact use (guard7Lv104 ⟨j.val-104,by omega⟩) (by change 104+(j.val-104)=j.val;omega)
  exact use (guard7Lv112 ⟨j.val-112,by omega⟩) (by change 112+(j.val-112)=j.val;omega)
end Cached8101.Cross.Hall
