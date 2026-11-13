(** Independently decoded level operands can share a finite physical name
    decoding budget; increasing that budget preserves exact successful reads. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaLArenaNameStores AguaLArenaNameSyntax
  AguaLArenaNameMemorySyntax AguaLArenaLevelDenotation AguaLArenaLevelSyntax
  AguaLArenaNamedLevelExtension AguaLFrontLevelMeaning.
Import X64Words AguaLArenaNameStores AguaLArenaNameSyntax AguaLArenaNameMemorySyntax
  AguaLArenaLevelDenotation AguaLArenaLevelSyntax AguaLArenaNamedLevelExtension AguaLFrontLevelMeaning.
Unset Implicit Arguments.
Module AguaLFrontLevelFuel.
Theorem front_level_names_fuel_mono names levels m nf nf' depth h level :
  NameStores names m -> (nf<=nf')%nat ->
  denoteSyntaxLevel (denoteMemorySyntaxName m nf) levels depth h=Some level ->
  denoteSyntaxLevel (denoteMemorySyntaxName m nf') levels depth h=Some level.
Proof.
  intros Names Bound Read;unfold denoteSyntaxLevel in *.
  destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) levels depth h) as [tree|] eqn:Tree;[|discriminate].
  assert (After:denoteLevel Syntax.Name (denoteMemorySyntaxName m nf') levels depth h=Some tree).
  { eapply named_level_evaluation_extend;[|exact Tree].
    intros key name Decoded.
    rewrite (name_memory_syntax_readback names m nf' key Names).
    rewrite (name_memory_syntax_readback names m nf key Names) in Decoded.
    exact (syntax_name_mono names nf nf' key name Bound Decoded). }
  rewrite After;exact Read.
Qed.
Theorem front_level_pair_read names levels m a b u v :
  NameStores names m -> FrontLevelMeaning levels m a u -> FrontLevelMeaning levels m b v ->
  exists nf da db,
    denoteSyntaxLevel (denoteMemorySyntaxName m nf) levels da a=Some u /\
    denoteSyntaxLevel (denoteMemorySyntaxName m nf) levels db b=Some v.
Proof.
  intros Names [na [da A]] [nb [db B]];exists (Nat.max na nb),da,db;split.
  - eapply front_level_names_fuel_mono;[exact Names|apply Nat.le_max_l|exact A].
  - eapply front_level_names_fuel_mono;[exact Names|apply Nat.le_max_r|exact B].
Qed.
Print Assumptions front_level_pair_read.
End AguaLFrontLevelFuel.
