(** The complete actual classifier dispatch agrees with the source key switch
    on the same physical modular byte observations, including unknown keys. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontKeyOracle
 AguaLFrontSourceKeyGroup1 AguaLFrontSourceKeyGroup2 AguaLFrontSourceKeyGroup3
 AguaLFrontSourceKeyGroup4 AguaLFrontSourceKeyGroup5 AguaLFrontSourceKeyGroup6.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontKeyDecision
 AguaLFrontKeyWords AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontKeyOracle.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceKeyDispatch.
Local Opaque word byte U W B UB add eqb.
Lemma member_natural letters first : Forall(fun n=>0<=n<wordModulus)letters ->
 memberValue letters first=existsb(Nat.eqb(Z.to_nat(U first)))(map Z.to_nat letters).
Proof.
 intro Bounds;unfold memberValue;induction Bounds;cbn [map existsb];[reflexivity|].
 rewrite word_eq_natural by exact H;now rewrite IHBounds.
Qed.
Lemma member_true ns i : existsb(Nat.eqb i)ns=true -> In i ns.
Proof.
 intro Exists;apply existsb_exists in Exists as [n [Member Eq]].
 apply Nat.eqb_eq in Eq;subst n;exact Member.
Qed.
Lemma member_false ns i : existsb(Nat.eqb i)ns=false -> ~In i ns.
Proof.
 intros False Member;assert(existsb(Nat.eqb i)ns=true).
 { apply existsb_exists;exists i;split;[exact Member|apply Nat.eqb_refl]. }
 congruence.
Qed.
Theorem dispatch_source m index count first :
 dispatchValue frontKeyGroups m index count first=
 W(Z.of_nat(keyCode(keyOracle(keyRead m index)(Z.to_nat(U first))(Z.to_nat(U count))))).
Proof.
 unfold frontKeyGroups;cbn [dispatchValue groupLetters groupTree].
 repeat rewrite member_natural by (repeat constructor;unfold wordModulus;lia).
 change ((if existsb(Nat.eqb(Z.to_nat(U first)))[105;100]%nat then AguaLFrontKeyGroup1.AguaLFrontKeyGroup1.groupValue m index count first else (if existsb(Nat.eqb(Z.to_nat(U first)))[110;104;111]%nat then AguaLFrontKeyGroup2.AguaLFrontKeyGroup2.groupValue m index count first else (if existsb(Nat.eqb(Z.to_nat(U first)))[115;116;113]%nat then AguaLFrontKeyGroup3.AguaLFrontKeyGroup3.groupValue m index count first else (if existsb(Nat.eqb(Z.to_nat(U first)))[114;118;107;117]%nat then AguaLFrontKeyGroup4.AguaLFrontKeyGroup4.groupValue m index count first else (if existsb(Nat.eqb(Z.to_nat(U first)))[112;108;99]%nat then AguaLFrontKeyGroup5.AguaLFrontKeyGroup5.groupValue m index count first else (if existsb(Nat.eqb(Z.to_nat(U first)))[97;98;109;102]%nat then AguaLFrontKeyGroup6.AguaLFrontKeyGroup6.groupValue m index count first else W 0)))))) = W(Z.of_nat(keyCode(keyOracle(keyRead m index)(Z.to_nat(U first))(Z.to_nat(U count)))))).
 set(h:=Z.to_nat(U first)).
 assert(First:first=W(Z.of_nat h)).
 { unfold h;rewrite Z2Nat.id by apply(U_range first);apply U_injective;rewrite U_W,Z.mod_small by apply(U_range first);reflexivity. }
 destruct(existsb(Nat.eqb h)[105;100]%nat)eqn:G1.
 - apply member_true in G1;rewrite First;apply AguaLFrontSourceKeyGroup1.group_selected;exact G1.
 - destruct(existsb(Nat.eqb h)[110;104;111]%nat)eqn:G2.
   + apply member_true in G2;rewrite First;apply AguaLFrontSourceKeyGroup2.group_selected;exact G2.
   + destruct(existsb(Nat.eqb h)[115;116;113]%nat)eqn:G3.
     * apply member_true in G3;rewrite First;apply AguaLFrontSourceKeyGroup3.group_selected;exact G3.
     * destruct(existsb(Nat.eqb h)[114;118;107;117]%nat)eqn:G4.
       -- apply member_true in G4;rewrite First;apply AguaLFrontSourceKeyGroup4.group_selected;exact G4.
       -- destruct(existsb(Nat.eqb h)[112;108;99]%nat)eqn:G5.
          ++ apply member_true in G5;rewrite First;apply AguaLFrontSourceKeyGroup5.group_selected;exact G5.
          ++ destruct(existsb(Nat.eqb h)[97;98;109;102]%nat)eqn:G6.
             ** apply member_true in G6;rewrite First;apply AguaLFrontSourceKeyGroup6.group_selected;exact G6.
             ** apply member_false in G1,G2,G3,G4,G5,G6.
                rewrite unknown;[reflexivity|].
                unfold knownHeads;cbn [In] in *;tauto.
Qed.
Print Assumptions dispatch_source.
End AguaLFrontSourceKeyDispatch.
