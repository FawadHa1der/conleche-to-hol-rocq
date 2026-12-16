(** The two parser results are enough for every pending value.
    Prelude insertion and hoisting preserve this property even when
    declarations change position. No worker outcome is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax Frontend ExportLocated ExportFastDriver
  ExportValueFvars ExportFastValueFvars SourcePreludeBytes SourcePreludeParse
  SourcePreparation SourceFastFrontend SourceCheckerSplit CachedPending
  AguaLFrontAllFileFast AguaLPreparedSourceRows AguaLPendingRichQueue AguaLPendingWorker.
Import ListNotations ExportValueFvars AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLPendingRichQueue AguaLPendingWorker.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingParsedFvars.
Local Opaque SourcePreludeBytes.bytes SourcePreludeParse.state SourcePreludeParse.declarations
  ExportLocated.addressSpace ExportFastDriver.parseBytesAt SourcePreparation.prepare.
Lemma builtin : Forall noFvars SourcePreludeParse.declarations.
Proof.
  pose proof SourceFastFrontend.builtin_parsed as Read.
  unfold SourceFastFrontend.builtinPreludeE,SourceFastFrontend.declarationsOf in Read.
  destruct (ExportFastDriver.parseBytes SourcePreludeBytes.bytes)
    as [err|st] eqn:Parse;[discriminate|].
  injection Read as Same. rewrite <- Same.
  exact (proj2 (ExportFastValueFvars.bytes ExportLocated.addressSpace SourcePreludeBytes.bytes st Parse)).
Qed.
Lemma parsed input user :
  Parsed input user -> Forall noFvars (st_decls user).
Proof.
  intros [_ [Run _]]. exact (proj2 (ExportFastValueFvars.bytes ExportLocated.addressSpace (octets input) user Run)).
Qed.
Theorem prepared input user :
  Parsed input user -> Forall noFvars (preparedDecls user).
Proof.
  intro Read. exact (SourcePreparation.closed_property noFvars _ _ builtin (parsed _ _ Read)).
Qed.
Lemma value_at input user i d :
  Parsed input user -> nth_error (preparedDecls user) i = Some d -> noFvars d.
Proof.
  intros Read At. pose proof (prepared _ _ Read) as All. rewrite Forall_forall in All.
  exact (All _ (nth_error_In _ _ At)).
Qed.
Theorem theorem_value input user i cv e :
  Parsed input user -> nth_error (preparedDecls user) i = Some (DeclThm cv e) ->
  hasFvar e = false.
Proof. intros Read At. exact (value_at _ _ _ _ Read At). Qed.
Theorem pending input user pc entry :
  Parsed input user -> at_position (preparedDecls user) pc entry ->
  hasFvar (body_expr entry) = false.
Proof.
  intros Read (d & g & At & Group & _ & Entry). subst entry.
  pose proof (value_at _ _ _ _ Read At) as Good.
  destruct d; cbn [from_declaration] in Group; try discriminate Group;
    injection Group as Eq; subst g; exact Good.
Qed.
End AguaLPendingParsedFvars.
Print Assumptions ExportValueFvars.expression ExportValueFvars.declaration
  ExportValueFvars.apply_line ExportValueFvars.lines ExportFastValueFvars.bytes
  ExportFastValueFvars.parsed_chunks AguaLPendingParsedFvars.builtin
  AguaLPendingParsedFvars.prepared AguaLPendingParsedFvars.theorem_value
  AguaLPendingParsedFvars.pending.
