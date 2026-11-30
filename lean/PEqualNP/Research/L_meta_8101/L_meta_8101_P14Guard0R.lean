import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FastGuard
namespace Cached8101.Cross.Hall
attribute [local instance 3000] fastGuard Finset.decidableDforallFinset Finset.decidableExistsAndFinset List.decidableBEx
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
def tab0R (j:Fin 120):List Entry:=(#[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨8,22,22⟩],[⟨7,22,22⟩],[],[],[⟨8,14,14⟩],[⟨7,14,14⟩],[],[],[],[],[⟨4,22,22⟩,⟨5,14,14⟩],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[⟨8,21,21⟩],[⟨7,21,21⟩],[],[],[⟨8,13,13⟩],[⟨7,13,13⟩],[],[],[],[],[⟨4,21,21⟩,⟨5,13,13⟩],[],[],[],[],[],[],[],[],[],[],[⟨8,19,19⟩],[⟨7,19,19⟩],[],[],[⟨8,11,11⟩],[⟨7,11,11⟩],[],[],[],[],[⟨4,19,19⟩,⟨5,11,11⟩],[],[],[],[],[⟨8,7,7⟩],[⟨7,7,7⟩],[],[],[],[],[],[],[],[],[⟨4,7,7⟩],[],[],[],[⟨8,7,7⟩],[⟨7,7,7⟩],[],[],[],[],[⟨0,22,22⟩,⟨1,21,21⟩,⟨2,19,19⟩,⟨3,7,7⟩,⟨5,7,7⟩],[],[],[],[],[],[⟨0,14,14⟩,⟨1,13,13⟩,⟨2,11,11⟩,⟨4,7,7⟩],[],[],[],[],[],[]]:Array (List Entry))[j.val]!
theorem guard0Rv0 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨0+j.val,by omega⟩)) (tab0R ⟨0+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv8 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨8+j.val,by omega⟩)) (tab0R ⟨8+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv16 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨16+j.val,by omega⟩)) (tab0R ⟨16+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv24 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨24+j.val,by omega⟩)) (tab0R ⟨24+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv32 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨32+j.val,by omega⟩)) (tab0R ⟨32+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv40 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨40+j.val,by omega⟩)) (tab0R ⟨40+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv48 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨48+j.val,by omega⟩)) (tab0R ⟨48+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv56 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨56+j.val,by omega⟩)) (tab0R ⟨56+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv64 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨64+j.val,by omega⟩)) (tab0R ⟨64+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv72 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨72+j.val,by omega⟩)) (tab0R ⟨72+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv80 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨80+j.val,by omega⟩)) (tab0R ⟨80+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv88 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨88+j.val,by omega⟩)) (tab0R ⟨88+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv96 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨96+j.val,by omega⟩)) (tab0R ⟨96+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv104 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨104+j.val,by omega⟩)) (tab0R ⟨104+j.val,by omega⟩):=by decide +kernel
theorem guard0Rv112 : ∀j:Fin 8,Guard (oriented 0 true) (mask (m3 ⟨112+j.val,by omega⟩)) (tab0R ⟨112+j.val,by omega⟩):=by decide +kernel
theorem guard0R (j:Fin 120):Guard (oriented 0 true) (mask (m3 j)) (tab0R j):=by
  have use {a b:Fin 120} (v:Guard (oriented 0 true) (mask (m3 a)) (tab0R a)) (h:a.val=b.val):Guard (oriented 0 true) (mask (m3 b)) (tab0R b):=Fin.ext h ▸ v
  by_cases h0:j.val<8
  · exact use (guard0Rv0 ⟨j.val-0,by omega⟩) (by change 0+(j.val-0)=j.val;omega)
  by_cases h8:j.val<16
  · exact use (guard0Rv8 ⟨j.val-8,by omega⟩) (by change 8+(j.val-8)=j.val;omega)
  by_cases h16:j.val<24
  · exact use (guard0Rv16 ⟨j.val-16,by omega⟩) (by change 16+(j.val-16)=j.val;omega)
  by_cases h24:j.val<32
  · exact use (guard0Rv24 ⟨j.val-24,by omega⟩) (by change 24+(j.val-24)=j.val;omega)
  by_cases h32:j.val<40
  · exact use (guard0Rv32 ⟨j.val-32,by omega⟩) (by change 32+(j.val-32)=j.val;omega)
  by_cases h40:j.val<48
  · exact use (guard0Rv40 ⟨j.val-40,by omega⟩) (by change 40+(j.val-40)=j.val;omega)
  by_cases h48:j.val<56
  · exact use (guard0Rv48 ⟨j.val-48,by omega⟩) (by change 48+(j.val-48)=j.val;omega)
  by_cases h56:j.val<64
  · exact use (guard0Rv56 ⟨j.val-56,by omega⟩) (by change 56+(j.val-56)=j.val;omega)
  by_cases h64:j.val<72
  · exact use (guard0Rv64 ⟨j.val-64,by omega⟩) (by change 64+(j.val-64)=j.val;omega)
  by_cases h72:j.val<80
  · exact use (guard0Rv72 ⟨j.val-72,by omega⟩) (by change 72+(j.val-72)=j.val;omega)
  by_cases h80:j.val<88
  · exact use (guard0Rv80 ⟨j.val-80,by omega⟩) (by change 80+(j.val-80)=j.val;omega)
  by_cases h88:j.val<96
  · exact use (guard0Rv88 ⟨j.val-88,by omega⟩) (by change 88+(j.val-88)=j.val;omega)
  by_cases h96:j.val<104
  · exact use (guard0Rv96 ⟨j.val-96,by omega⟩) (by change 96+(j.val-96)=j.val;omega)
  by_cases h104:j.val<112
  · exact use (guard0Rv104 ⟨j.val-104,by omega⟩) (by change 104+(j.val-104)=j.val;omega)
  exact use (guard0Rv112 ⟨j.val-112,by omega⟩) (by change 112+(j.val-112)=j.val;omega)
end Cached8101.Cross.Hall
