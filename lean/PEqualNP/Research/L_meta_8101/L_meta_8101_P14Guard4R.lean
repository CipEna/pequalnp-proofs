import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 3000] fastGuard Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
def tab4R (j:Fin 120):List Entry:=(#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨7,770,770⟩,⟨9,546,546⟩],[⟨6,770,770⟩,⟨8,530,530⟩],[⟨7,530,530⟩],[⟨6,546,546⟩],[],[],[],[],[],[],[],[],[],[⟨3,770,770⟩],[],[⟨3,546,546⟩],[⟨3,530,530⟩],[],[],[],[],[],[],[],[],[],[],[],[⟨7,769,769⟩,⟨9,545,545⟩],[⟨6,769,769⟩,⟨8,529,529⟩],[⟨7,529,529⟩],[⟨6,545,545⟩],[],[],[],[],[],[],[],[],[],[⟨3,769,769⟩],[],[⟨3,545,545⟩],[⟨3,529,529⟩],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨8,515,515⟩],[⟨7,515,515⟩],[],[⟨9,515,515⟩],[],[],[⟨6,515,515⟩],[⟨0,770,770⟩,⟨1,769,769⟩,⟨8,515,515⟩,⟨9,515,515⟩],[⟨7,515,515⟩],[⟨0,546,546⟩,⟨1,545,545⟩,⟨5,515,515⟩,⟨7,515,515⟩],[⟨0,530,530⟩,⟨1,529,529⟩,⟨4,515,515⟩,⟨6,515,515⟩],[⟨6,515,515⟩],[],[],[],[],[],[],[],[],[⟨3,515,515⟩],[],[],[],[],[⟨3,515,515⟩],[],[],[],[⟨3,515,515⟩],[⟨3,515,515⟩],[],[]]:Array (List Entry))[j.val]!
theorem guard4Rv0 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨0+j.val,by omega⟩)) (tab4R ⟨0+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv8 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨8+j.val,by omega⟩)) (tab4R ⟨8+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv16 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨16+j.val,by omega⟩)) (tab4R ⟨16+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv24 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨24+j.val,by omega⟩)) (tab4R ⟨24+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv32 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨32+j.val,by omega⟩)) (tab4R ⟨32+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv40 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨40+j.val,by omega⟩)) (tab4R ⟨40+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv48 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨48+j.val,by omega⟩)) (tab4R ⟨48+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv56 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨56+j.val,by omega⟩)) (tab4R ⟨56+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv64 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨64+j.val,by omega⟩)) (tab4R ⟨64+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv72 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨72+j.val,by omega⟩)) (tab4R ⟨72+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv80 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨80+j.val,by omega⟩)) (tab4R ⟨80+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv88 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨88+j.val,by omega⟩)) (tab4R ⟨88+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv96 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨96+j.val,by omega⟩)) (tab4R ⟨96+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv104 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨104+j.val,by omega⟩)) (tab4R ⟨104+j.val,by omega⟩):=by decide +kernel
theorem guard4Rv112 : ∀j:Fin 8,Guard (oriented 4 true) (mask (m3 ⟨112+j.val,by omega⟩)) (tab4R ⟨112+j.val,by omega⟩):=by decide +kernel
theorem guard4R (j:Fin 120):Guard (oriented 4 true) (mask (m3 j)) (tab4R j):=by
  have use {a b:Fin 120} (v:Guard (oriented 4 true) (mask (m3 a)) (tab4R a)) (h:a.val=b.val):Guard (oriented 4 true) (mask (m3 b)) (tab4R b):=Fin.ext h ▸ v
  by_cases h0:j.val<8
  · exact use (guard4Rv0 ⟨j.val-0,by omega⟩) (by change 0+(j.val-0)=j.val;omega)
  by_cases h8:j.val<16
  · exact use (guard4Rv8 ⟨j.val-8,by omega⟩) (by change 8+(j.val-8)=j.val;omega)
  by_cases h16:j.val<24
  · exact use (guard4Rv16 ⟨j.val-16,by omega⟩) (by change 16+(j.val-16)=j.val;omega)
  by_cases h24:j.val<32
  · exact use (guard4Rv24 ⟨j.val-24,by omega⟩) (by change 24+(j.val-24)=j.val;omega)
  by_cases h32:j.val<40
  · exact use (guard4Rv32 ⟨j.val-32,by omega⟩) (by change 32+(j.val-32)=j.val;omega)
  by_cases h40:j.val<48
  · exact use (guard4Rv40 ⟨j.val-40,by omega⟩) (by change 40+(j.val-40)=j.val;omega)
  by_cases h48:j.val<56
  · exact use (guard4Rv48 ⟨j.val-48,by omega⟩) (by change 48+(j.val-48)=j.val;omega)
  by_cases h56:j.val<64
  · exact use (guard4Rv56 ⟨j.val-56,by omega⟩) (by change 56+(j.val-56)=j.val;omega)
  by_cases h64:j.val<72
  · exact use (guard4Rv64 ⟨j.val-64,by omega⟩) (by change 64+(j.val-64)=j.val;omega)
  by_cases h72:j.val<80
  · exact use (guard4Rv72 ⟨j.val-72,by omega⟩) (by change 72+(j.val-72)=j.val;omega)
  by_cases h80:j.val<88
  · exact use (guard4Rv80 ⟨j.val-80,by omega⟩) (by change 80+(j.val-80)=j.val;omega)
  by_cases h88:j.val<96
  · exact use (guard4Rv88 ⟨j.val-88,by omega⟩) (by change 88+(j.val-88)=j.val;omega)
  by_cases h96:j.val<104
  · exact use (guard4Rv96 ⟨j.val-96,by omega⟩) (by change 96+(j.val-96)=j.val;omega)
  by_cases h104:j.val<112
  · exact use (guard4Rv104 ⟨j.val-104,by omega⟩) (by change 104+(j.val-104)=j.val;omega)
  exact use (guard4Rv112 ⟨j.val-112,by omega⟩) (by change 112+(j.val-112)=j.val;omega)
end Cached8101.Cross.Hall
