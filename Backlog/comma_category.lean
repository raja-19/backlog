import Mathlib

namespace CategoryTheory

open Category

variable {A B T X : Type*} [Category A] [Category B] [Category T] [Category X]
variable {L : A ⥤ T} {R : B ⥤ T}

open Functor

namespace Comma

def liftEquivFunctor :
    Comma ((Functor.whiskeringRight X A T).obj L)
      ((Functor.whiskeringRight X B T).obj R) ⥤ (X ⥤ Comma L R) where
  obj F := {
    obj x := {
      left := F.left.obj x
      right := F.right.obj x
      hom := F.hom.app x
    }
    map f := {
      left := F.left.map f
      right := F.right.map f
      w := F.hom.naturality f }
  }
  map {F G} φ := {
    app x := {
      left := φ.left.app x
      right := φ.right.app x
      w := congr($(φ.w).app x)
    }
  }

def liftEquivInverse :
    (X ⥤ Comma L R) ⥤ Comma ((Functor.whiskeringRight X A T).obj L)
      ((Functor.whiskeringRight X B T).obj R) where
  obj F := {
    left := F ⋙ Comma.fst L R
    right := F ⋙ Comma.snd L R
    hom := F.whiskerLeft (Comma.natTrans L R) }

  map {F} {G} φ := {
    left := Functor.whiskerRight φ _
    right := Functor.whiskerRight φ _ }

def liftEquiv :
    Comma ((Functor.whiskeringRight X A T).obj L)
      ((Functor.whiskeringRight X B T).obj R) ≌ (X ⥤ Comma L R) where
  functor := liftEquivFunctor
  inverse := liftEquivInverse
  unitIso := NatIso.ofComponents (fun _ ↦ Comma.isoMk (Iso.refl _ ) (Iso.refl _)
    (by ext; simp [liftEquivInverse, liftEquivFunctor]))
  counitIso := NatIso.ofComponents (fun _ ↦ by
    refine NatIso.ofComponents (fun _ => Comma.isoMk (Iso.refl _) (Iso.refl _)
      (by simp [liftEquivInverse, liftEquivFunctor])))

end Comma
