module
public import Fourier.Phase3.Chunks
public import Fourier.Phase3.Cases
public import Fourier.Phase3.Sound
public import Fourier.Reduction

/-! Every item is tied to the original leaf and to the selected product witnesses. -/
@[expose] public section
namespace Fourier.Batch
open Cert

set_option maxRecDepth 8192
set_option maxHeartbeats 500000000

theorem gathered : gather certificate witnesses root = items := by
  have h : (gather certificate witnesses root == items) = true := by decide +kernel
  exact eq_of_beq h

def ItemsValid {m : ℕ} (a : Fin m → ℝ) (ps : List Item) : Prop :=
  ∀ p ∈ ps, InBox a p.box → Poly.ValidDigits a (coeffs p.row) 1 p.v

theorem join_valid {m : ℕ} {a : Fin m → ℝ} {ps qs : List Item}
    (l : ItemsValid a ps) (r : ItemsValid a qs) : ItemsValid a (ps ++ qs) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (l p) (r p)

theorem every_item {m : ℕ} (a : Fin m → ℝ) (s : Ready a) : ItemsValid a items :=
  (join_valid
      (join_valid
      (join_valid
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs000 hints000 verified000)
      (batch_sound a s inputs001 hints001 verified001))
      (join_valid
      (batch_sound a s inputs002 hints002 verified002)
      (join_valid
      (batch_sound a s inputs003 hints003 verified003)
      (batch_sound a s inputs004 hints004 verified004))))
      (join_valid
      (join_valid
      (batch_sound a s inputs005 hints005 verified005)
      (join_valid
      (batch_sound a s inputs006 hints006 verified006)
      (batch_sound a s inputs007 hints007 verified007)))
      (join_valid
      (batch_sound a s inputs008 hints008 verified008)
      (join_valid
      (batch_sound a s inputs009 hints009 verified009)
      (batch_sound a s inputs010 hints010 verified010)))))
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs011 hints011 verified011)
      (batch_sound a s inputs012 hints012 verified012))
      (join_valid
      (batch_sound a s inputs013 hints013 verified013)
      (join_valid
      (batch_sound a s inputs014 hints014 verified014)
      (batch_sound a s inputs015 hints015 verified015))))
      (join_valid
      (join_valid
      (batch_sound a s inputs016 hints016 verified016)
      (join_valid
      (batch_sound a s inputs017 hints017 verified017)
      (batch_sound a s inputs018 hints018 verified018)))
      (join_valid
      (batch_sound a s inputs019 hints019 verified019)
      (join_valid
      (batch_sound a s inputs020 hints020 verified020)
      (batch_sound a s inputs021 hints021 verified021))))))
      (join_valid
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs022 hints022 verified022)
      (batch_sound a s inputs023 hints023 verified023))
      (join_valid
      (batch_sound a s inputs024 hints024 verified024)
      (join_valid
      (batch_sound a s inputs025 hints025 verified025)
      (batch_sound a s inputs026 hints026 verified026))))
      (join_valid
      (join_valid
      (batch_sound a s inputs027 hints027 verified027)
      (join_valid
      (batch_sound a s inputs028 hints028 verified028)
      (batch_sound a s inputs029 hints029 verified029)))
      (join_valid
      (batch_sound a s inputs030 hints030 verified030)
      (join_valid
      (batch_sound a s inputs031 hints031 verified031)
      (batch_sound a s inputs032 hints032 verified032)))))
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs033 hints033 verified033)
      (batch_sound a s inputs034 hints034 verified034))
      (join_valid
      (batch_sound a s inputs035 hints035 verified035)
      (join_valid
      (batch_sound a s inputs036 hints036 verified036)
      (batch_sound a s inputs037 hints037 verified037))))
      (join_valid
      (join_valid
      (batch_sound a s inputs038 hints038 verified038)
      (join_valid
      (batch_sound a s inputs039 hints039 verified039)
      (batch_sound a s inputs040 hints040 verified040)))
      (join_valid
      (batch_sound a s inputs041 hints041 verified041)
      (join_valid
      (batch_sound a s inputs042 hints042 verified042)
      (batch_sound a s inputs043 hints043 verified043)))))))
      (join_valid
      (join_valid
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs044 hints044 verified044)
      (batch_sound a s inputs045 hints045 verified045))
      (join_valid
      (batch_sound a s inputs046 hints046 verified046)
      (join_valid
      (batch_sound a s inputs047 hints047 verified047)
      (batch_sound a s inputs048 hints048 verified048))))
      (join_valid
      (join_valid
      (batch_sound a s inputs049 hints049 verified049)
      (join_valid
      (batch_sound a s inputs050 hints050 verified050)
      (batch_sound a s inputs051 hints051 verified051)))
      (join_valid
      (batch_sound a s inputs052 hints052 verified052)
      (join_valid
      (batch_sound a s inputs053 hints053 verified053)
      (batch_sound a s inputs054 hints054 verified054)))))
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs055 hints055 verified055)
      (batch_sound a s inputs056 hints056 verified056))
      (join_valid
      (batch_sound a s inputs057 hints057 verified057)
      (join_valid
      (batch_sound a s inputs058 hints058 verified058)
      (batch_sound a s inputs059 hints059 verified059))))
      (join_valid
      (join_valid
      (batch_sound a s inputs060 hints060 verified060)
      (join_valid
      (batch_sound a s inputs061 hints061 verified061)
      (batch_sound a s inputs062 hints062 verified062)))
      (join_valid
      (batch_sound a s inputs063 hints063 verified063)
      (join_valid
      (batch_sound a s inputs064 hints064 verified064)
      (batch_sound a s inputs065 hints065 verified065))))))
      (join_valid
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs066 hints066 verified066)
      (batch_sound a s inputs067 hints067 verified067))
      (join_valid
      (batch_sound a s inputs068 hints068 verified068)
      (join_valid
      (batch_sound a s inputs069 hints069 verified069)
      (batch_sound a s inputs070 hints070 verified070))))
      (join_valid
      (join_valid
      (batch_sound a s inputs071 hints071 verified071)
      (join_valid
      (batch_sound a s inputs072 hints072 verified072)
      (batch_sound a s inputs073 hints073 verified073)))
      (join_valid
      (batch_sound a s inputs074 hints074 verified074)
      (join_valid
      (batch_sound a s inputs075 hints075 verified075)
      (batch_sound a s inputs076 hints076 verified076)))))
      (join_valid
      (join_valid
      (join_valid
      (batch_sound a s inputs077 hints077 verified077)
      (batch_sound a s inputs078 hints078 verified078))
      (join_valid
      (batch_sound a s inputs079 hints079 verified079)
      (join_valid
      (batch_sound a s inputs080 hints080 verified080)
      (batch_sound a s inputs081 hints081 verified081))))
      (join_valid
      (join_valid
      (batch_sound a s inputs082 hints082 verified082)
      (join_valid
      (batch_sound a s inputs083 hints083 verified083)
      (batch_sound a s inputs084 hints084 verified084)))
      (join_valid
      (batch_sound a s inputs085 hints085 verified085)
      (join_valid
      (batch_sound a s inputs086 hints086 verified086)
      (batch_sound a s inputs087 hints087 verified087))))))))

end Fourier.Batch

namespace Fourier
open Batch Cert

theorem product_control : ProductControl := by
  intro m a hm hn ha hs hc _ hp hu hrow
  have s : Ready a := ⟨hm,hn,ha,hs,hc,hp,hu,hrow⟩
  apply gather_sound a hm ha hs certificate witnesses root valid_splits arithmetic_ok
    (fun _ => le_rfl) (fun _ => Nat.zero_le _)
  rw [gathered]
  exact every_item a s

end Fourier
