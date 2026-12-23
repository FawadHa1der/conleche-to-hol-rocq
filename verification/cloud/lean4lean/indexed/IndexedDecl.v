(** Closed equations for the two indexed cases of Singleton. Keep all
    three original names. w = true inserts an identity redex in the index.
    U and v are independent here. The compiler determines them later. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel TypingLemmas EnvDeclTheory Inductive.
From Joint Require Import Singleton.
Import ListNotations.

Definition nameB := Singleton.owner.
Definition nameC := Singleton.maker.
Definition nameF := rec_name nameB.
Definition B := VConst nameB [].
Definition C := VConst nameC [].
Definition prop := VSort VLZero.
Definition index (w:bool) x :=
  if w then VApp (VLam prop (VBVar 0)) x else x.
Definition bSig := Build_VConstant 0 (VForallE prop prop).
Definition cSig w := Build_VConstant 0
  (VForallE prop (VApp B (index w (VBVar 0)))).
Definition motive v := VForallE prop (VForallE (VApp B (VBVar 0)) (VSort v)).
Definition fibre i x t := VApp (VApp (VBVar i) x) t.
Definition result w i := fibre i (index w (VBVar 0)) (VApp C (VBVar 0)).
Definition minor w := VForallE prop (result w 1).
Definition recTy w v := VForallE (motive v) (VForallE (minor w)
  (VForallE prop (VForallE (VApp B (VBVar 0)) (fibre 3 (VBVar 1) (VBVar 0))))).
Definition fSig w U v := Build_VConstant U (recTy w v).
Definition bind w v t := VLam (motive v) (VLam (minor w) (VLam prop t)).
Definition prod w v t := VForallE (motive v) (VForallE (minor w) (VForallE prop t)).
Definition call w U :=
  VApp (VApp (VApp (VApp (VConst nameF (vlevel_params U)) (VBVar 2))
    (VBVar 1)) (index w (VBVar 0))) (VApp C (VBVar 0)).
Definition branch := VApp (VBVar 1) (VBVar 0).
Definition rule w U v := Build_VDefEq U (bind w v (call w U))
  (bind w v branch) (prod w v (result w 2)).
Definition decl w U v := Build_VInductDecl 0 0
  [Build_VInductiveType (Build_VConstVal bSig nameB) [Build_VConstVal (cSig w) nameC]]
  [Build_VConstVal (fSig w U v) nameF] [rule w U v].

Lemma sole_rule w U v df : In df (vid_iotas (decl w U v)) <-> df = rule w U v.
Proof. cbn [decl vid_iotas In]. intuition congruence. Qed.

Print Assumptions sole_rule.
