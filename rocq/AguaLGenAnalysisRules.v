(** Consequences of identifying gen's check fields with the proved analysis.
    No check is postulated sound independently of its computation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLGen AguaLBceConnect AguaLGenErrorContract.
Import X64Words AguaLGen AguaLBceConnect AguaLGenErrorContract.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenAnalysisRules.
Lemma analysis_minimum c l : Analysis c l -> MinimumFacts c l.
Proof. intros [ctx [minimum [table [fa [E [H M]]]]]]; exact M. Qed.
Lemma analysis_byte c l a i j : Analysis c l -> checkByte c a i=false -> AguaL.evalE i l=AguaL.Ok j ->
  U j<Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)).
Proof. intros [ctx [minimum [table [fa [E [H M]]]]]] C I; subst c; eapply check_byte_omitted; eauto. Qed.
Lemma analysis_word c l a i mn j : Analysis c l ->
  Z.of_nat mn<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)) ->
  checkWord c a i mn=false -> AguaL.evalE i l=AguaL.Ok j -> U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)).
Proof. intros [ctx [minimum [table [fa [E [H M]]]]]] Min C I; subst c; eapply check_word_omitted; eauto. Qed.
Lemma analysis_tier c l a t i mn u j : Analysis c l ->
  Z.of_nat mn<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  checkTier c a t i mn=false -> AguaL.evalE t l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j ->
  U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))).
Proof. intros [ctx [minimum [table [fa [E [H M]]]]]] Min C T I; subst c; eapply check_tier_omitted; eauto. Qed.
Lemma analysis_packed c l a t i mn u j : Analysis c l ->
  Z.of_nat mn<=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  checkPacked c a t i mn=false -> AguaL.evalE t l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j ->
  U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))).
Proof. intros [ctx [minimum [table [fa [E [H M]]]]]] Min C T I; subst c; eapply check_packed_omitted; eauto. Qed.
Lemma analysis_rom c l i n j : Analysis c l -> checkRom c i n=false ->
  AguaL.evalE i l=AguaL.Ok j -> U j<Z.of_nat n.
Proof. intros [ctx [minimum [table [fa [E [H M]]]]]] C I; subst c; eapply check_rom_omitted; eauto. Qed.
Print Assumptions analysis_packed.
End AguaLGenAnalysisRules.
