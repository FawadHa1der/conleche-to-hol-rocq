(** Exact source between-window state and its serial reachability invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportFastDriver ExportStreamReached ExportRoundsPages ExportRoundsRuns
 ExportRoundsRunInvariant ExportRoundsCounters ExportRoundsHolds ExportRoundsPublishedPages ExportRoundsWindowPublication.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsGlobal.
Record GSt:=mkGSt{prior:ExportRoundsPages.Prior;counters:ExportRoundsCounters.Ctr;declarations:list Declaration;lineNo:nat;total:nat}.
Definition initial:=mkGSt ExportRoundsPages.initial ExportRoundsCounters.initial[]0 0.
Definition GOK width g:=exists st,ExportStreamReached.Reached width st[](lineNo g)(total g)/\
 ExportRoundsHolds.Holds st(ExportRoundsPages.tabs(prior g))(counters g)/\st_decls st=declarations g/\
 ExportRoundsWindowPublication.PriorInv(prior g)(counters g).
Lemma singleton A(v:A):ExportRoundsPublishedPages.Inv A(ExportRoundsPages.mkPages A[[v]][ExportRoundsRuns.mkRun 0 1 0]1)1.
Proof.
 split.
 - split;[split;[constructor|exact I]|constructor;[unfold ExportRoundsRunInvariant.Range;cbn;lia|constructor]].
 - split;[intros j Bound;cbn[ExportRoundsPages.count]in Bound;assert(j=0)by lia;subst;exists v;reflexivity|cbn;lia].
Qed.
Theorem initial_prior:ExportRoundsWindowPublication.PriorInv ExportRoundsPages.initial ExportRoundsCounters.initial.
Proof.
 split;[apply singleton|split;[apply singleton|]].
 split;[split;[exact I|constructor]|split;[intros j Bound;cbn in Bound;lia|reflexivity]].
Qed.
Theorem init width:GOK width initial.
Proof.
 exists StateD_init;split;[apply ExportStreamReached.initial|split].
 - constructor;intros[|j];reflexivity.
 - split;[reflexivity|exact initial_prior].
Qed.
Theorem finish width g:GOK width g->exists reads st,ExportFastDriver.parseChunksAt width reads=inr st/\st_decls st=declarations g.
Proof.
 intros[st[Reached[Held[Decls Prior]]]];destruct(ExportStreamReached.finish width st[](lineNo g)(total g)Reached)as[reads Run].
 exists reads,st;split;[exact Run|exact Decls].
Qed.
End ExportRoundsGlobal.
Print Assumptions ExportRoundsGlobal.init.
Print Assumptions ExportRoundsGlobal.finish.
