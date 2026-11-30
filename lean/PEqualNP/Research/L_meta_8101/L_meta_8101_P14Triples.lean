import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Masks
namespace Cached8101.Cross.Hall
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
def threeMasks:Array Nat:=#[7,11,19,35,67,131,259,515,13,21,37,69,133,261,517,25,41,73,137,265,521,49,81,145,273,529,97,161,289,545,193,321,577,385,641,769,14,22,38,70,134,262,518,26,42,74,138,266,522,50,82,146,274,530,98,162,290,546,194,322,578,386,642,770,28,44,76,140,268,524,52,84,148,276,532,100,164,292,548,196,324,580,388,644,772,56,88,152,280,536,104,168,296,552,200,328,584,392,648,776,112,176,304,560,208,336,592,400,656,784,224,352,608,416,672,800,448,704,832,896]
def m3 (i:Fin 120):Nat:=threeMasks[i.val]!
theorem m3bound (i:Fin 120):m3 i<1024:=(by decide :∀j:Fin 120,m3 j<1024) i

theorem listed3 (U:Finset I) (h:U.card=3):∃i:Fin 120,mask (m3 i)=U:=by
  let f:=fun i=>mask (m3 i)
  have distinct:Function.Injective m3:=by decide +kernel
  have sz:∀i,(f i).card=3:=by decide +kernel
  have inj:Function.Injective f:=fun i j eq=>distinct (maskInj (m3bound i) (m3bound j) eq)
  have sub:Finset.univ.image f⊆(Finset.univ:Finset I).powersetCard 3:=
    Finset.image_subset_iff.mpr (fun i _=>Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz i⟩)
  have eq:=Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ inj,Finset.card_powersetCard,Finset.card_univ,Finset.card_univ];decide)
  obtain ⟨i,_,hit⟩:=Finset.mem_image.mp (eq ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U,h⟩)
  exact ⟨i,hit⟩
end Cached8101.Cross.Hall
