(** The actual cmpCC mapping, including signed overflow and sign flags.
    Every L comparison agrees with the condition code after x64 subtraction. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs AguaL AguaLCompilerLeaf.
Import X64Words X64 X64Proofs AguaLCompilerLeaf.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerCmp.
Definition cmpCC c := match c with
  | AguaL.Eq=>CE | AguaL.Ne=>CNE | AguaL.Ult=>CB | AguaL.Ule=>CBE
  | AguaL.Slt=>CL | AguaL.Sle=>CLE end.
Lemma msb_signed w : msb w = (S w <? 0).
Proof.
  unfold msb. rewrite Z.testbit_eqb by lia.
  change (((U w / halfModulus) mod 2 =? 1) = (S w <? 0)).
  pose proof (U_range w) as H. unfold S.
  destruct (U w <? halfModulus) eqn:E.
  - apply Z.ltb_lt in E. rewrite Z.div_small by lia. change (false = (U w <? 0)).
    symmetry; apply Z.ltb_ge; lia.
  - apply Z.ltb_ge in E.
    assert (D : U w / halfModulus = 1).
    { symmetry; apply (Z.div_unique (U w) halfModulus 1 (U w-halfModulus)).
      - left; unfold wordModulus,halfModulus in *; lia.
      - ring. }
    rewrite D. change (true = (U w-wordModulus <? 0)). symmetry; apply Z.ltb_lt. unfold wordModulus,halfModulus in *; lia.
Qed.
Definition signAdjust w := if U w <? halfModulus then 0 else 1.
Lemma signed_decompose w : S w = U w-wordModulus*signAdjust w.
Proof. unfold S,signAdjust; destruct (U w <? halfModulus); ring. Qed.
Lemma signed_sub_congruent a b : exists k,
  S (sub a b) = S a-S b+wordModulus*k.
Proof.
  pose proof (Z.div_mod (U a-U b) wordModulus ltac:(unfold wordModulus; lia)) as E.
  rewrite <-sub_unsigned in E.
  exists (-((U a-U b)/wordModulus)-signAdjust (sub a b)+signAdjust a-signAdjust b).
  rewrite !signed_decompose. unfold wordModulus in *. lia.
Qed.
Lemma cmp_signed_less a b : test CL (subFlags a b (sub a b)) = (S a <? S b).
Proof.
  change (xorb (msb (sub a b)) (negb (Z.eqb (S (sub a b)) (S a-S b))) = (S a <? S b)).
  rewrite msb_signed. destruct (signed_sub_congruent a b) as [k E].
  pose proof (S_range a) as A; pose proof (S_range b) as B; pose proof (S_range (sub a b)) as V.
  destruct (S (sub a b) <? 0) eqn:EV;
  destruct (S (sub a b) =? S a-S b) eqn:EO;
  destruct (S a <? S b) eqn:EC; cbn; try reflexivity;
    try apply Z.ltb_lt in EV; try apply Z.ltb_ge in EV;
    try apply Z.eqb_eq in EO; try apply Z.eqb_neq in EO;
    try apply Z.ltb_lt in EC; try apply Z.ltb_ge in EC;
    unfold wordModulus,halfModulus in *; exfalso; lia.
Qed.
Lemma signed_injective a b : S a = S b -> a=b.
Proof. intro H; apply (f_equal W) in H; now rewrite !word_signed_roundtrip in H. Qed.
Lemma eqb_signed a b : Z.eqb (U a) (U b) = Z.eqb (S a) (S b).
Proof.
  destruct (U a =? U b) eqn:E.
  - apply Z.eqb_eq in E; apply U_injective in E; subst; now rewrite Z.eqb_refl.
  - apply Z.eqb_neq in E; symmetry; apply Z.eqb_neq. intro H; apply signed_injective in H; subst; contradiction.
Qed.
Lemma lt_or_eq_le x y : ((x <? y) || (x =? y))%bool = (x <=? y).
Proof.
  destruct (x <? y) eqn:L; destruct (x =? y) eqn:E; destruct (x <=? y) eqn:B;
    cbn; try reflexivity;
    try apply Z.ltb_lt in L; try apply Z.ltb_ge in L;
    try apply Z.eqb_eq in E; try apply Z.eqb_neq in E;
    try apply Z.leb_le in B; try apply Z.leb_gt in B; exfalso; lia.
Qed.
Lemma test_cle f : test CLE f = (test CL f || zf f)%bool.
Proof. reflexivity. Qed.
Theorem cmpCC_correct c a b :
  test (cmpCC c) (subFlags a b (sub a b)) = AguaL.evalCmp c a b.
Proof.
  destruct c; cbn [cmpCC AguaL.evalCmp].
  - apply cmp_equal.
  - apply cmp_not_equal.
  - apply cmp_unsigned_below.
  - change ((cf (subFlags a b (sub a b)) || zf (subFlags a b (sub a b)))%bool = (U a <=? U b)).
    rewrite sub_carry_unsigned,sub_zero_equal. apply lt_or_eq_le.
  - apply cmp_signed_less.
  - rewrite test_cle,cmp_signed_less,sub_zero_equal,eqb_signed. apply lt_or_eq_le.
Qed.
Print Assumptions cmpCC_correct.
End AguaLCompilerCmp.
