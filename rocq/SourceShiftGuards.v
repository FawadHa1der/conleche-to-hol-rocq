(** Injective annotated-leaf renaming preserves the source's exact leaf
    membership and scopeAllowed guard, including its bound-variable test. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation CoreLiterals
  SourceFrame SourceShift SourceShiftFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftGuards.
Import BlockInstallation BlockPositivity MajorPreparation CoreLiterals SourceFrame SourceShift SourceShiftFrames.
Lemma bool_ext:forall a b:bool,(a=true <->b=true) ->a=b.
Proof. intros[][]h;intuition discriminate. Qed.
Definition ofLeaf(l:nat*Expr):=EFVar(fst l)(snd l).
Lemma shifted_leaf:forall p l,ofLeaf(leaf p l)=shift p(ofLeaf l).
Proof. intros p[i ty];unfold ofLeaf,leaf;cbn[shift fst snd];destruct(p<=?i);reflexivity. Qed.
Lemma leaf_injective:forall p a b,leaf p a=leaf p b ->a=b.
Proof.
  intros p[i ty][j ty']h;pose proof(f_equal ofLeaf h)as he;rewrite !shifted_leaf in he;apply SourceShift.injective in he.
  unfold ofLeaf in he;cbn[fst snd]in he;inversion he;reflexivity.
Qed.
Lemma leaf_equality:forall p a b,leafEq(leaf p a)(leaf p b)=leafEq a b.
Proof.
  intros;apply bool_ext;unfold leafEq;rewrite !andb_true_iff,!Nat.eqb_eq,!eqExpr_true.
  split.
  - intros[hi ht];assert(he:leaf p a=leaf p b)by(destruct(leaf p a), (leaf p b);cbn in *;congruence).
    apply leaf_injective in he;subst;auto.
  - intros[hi ht];assert(a=b)by(destruct a,b;cbn in *;congruence);subst;auto.
Qed.
Lemma contains:forall xs p l,existsb(leafEq(leaf p l))(map(leaf p)xs)=existsb(leafEq l)xs.
Proof. induction xs;intros;cbn[map existsb];[reflexivity|rewrite leaf_equality,IHxs;reflexivity]. Qed.
Lemma all_contains:forall xs ys p,
  forallb(fun l=>existsb(leafEq l)(map(leaf p)ys))(map(leaf p)xs)=
  forallb(fun l=>existsb(leafEq l)ys)xs.
Proof. induction xs;intros;cbn[map forallb];[reflexivity|rewrite contains,IHxs;reflexivity]. Qed.
Lemma bounded:forall e p k,looseBVarsBounded k(shift p e)=looseBVarsBounded k e.
Proof. intros;apply bool_ext;rewrite !SourceFrame.bounded_spec,SourceShift.bound;reflexivity. Qed.
Theorem scope_allowed:forall d p fab major,p<=d ->WScoped d fab ->WScoped d major ->
  scopeAllowed(S d)(shift p fab)(shift p major)=scopeAllowed d fab major.
Proof.
  intros d p fab major hpd hf hm;unfold scopeAllowed.
  rewrite SourceShift.scoped by exact hpd;rewrite bounded.
  rewrite(SourceShiftFrames.leaves fab p d hf),(SourceShiftFrames.leaves major p d hm),all_contains;reflexivity.
Qed.
End SourceShiftGuards.
Print Assumptions SourceShiftGuards.scope_allowed.
