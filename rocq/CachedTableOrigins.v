(** Actual cached table installation retains constants and attributes
    every new table to one of the processed block members. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex CachedState CachedBlockOps CachedBlockTail CachedYields.
Import ListNotations.
Unset Implicit Arguments.
Module CachedTableOrigins.
Import CachedState CachedBlockOps CachedBlockTail CachedYields.
Module B:=InductiveBlocks.
Definition consts fe:=env_consts(SourceIndex.environment fe).
Definition tabs fe:=env_tables(SourceIndex.environment fe).
Definition Changes ns fe next:=consts next=consts fe /\forall t,In t(tabs next)->
 In t(tabs fe)\/In(pt_structName t)ns.
Lemma same ns fe:Changes ns fe fe.
Proof. split;[reflexivity|intros;left;assumption]. Qed.
Lemma compose ns ms a b c:Changes ns a b->Changes ms b c->Changes(ns++ms)a c.
Proof.
 intros[CsA TabsA][CsB TabsB];split;[congruence|intros t Member].
 destruct(TabsB t Member)as[Old|New].
 - destruct(TabsA t Old)as[Before|New];[left;exact Before|right;apply in_or_app;left;exact New].
 - right;apply in_or_app;right;exact New.
Qed.
Theorem single t c lps np nf sort guards cv fe:Yields(checkStructProjTable t c lps np nf sort guards cv fe)(Changes[t]fe).
Proof.
 unfold checkStructProjTable;repeat(apply bind;intro);apply pure;split;[reflexivity|].
 intros table[Head|Old];[right;subst table;left;reflexivity|left;exact Old].
Qed.
Theorem tables p entries:forall fe,Yields(checkBlockTables p entries fe)
 (Changes(map(fun entry=>cv_name(B.ms_cvT(fst entry)))entries)fe).
Proof.
 induction entries as[|[ms[cs us]]entries IH];intro fe;cbn[checkBlockTables].
 - apply pure;apply same.
 - eapply bind_using with(P:=Changes[cv_name(B.ms_cvT ms)]fe).
   + destruct cs as[|[cv nf][|extra cs]],us as[|sorts[|extraU us]];try(apply pure;apply same).
     destruct(B.ms_nIdx ms=?0);[apply single|apply pure;apply same].
   + intros next First;eapply mono;[apply IH|intros final Rest].
     exact(compose[cv_name(B.ms_cvT ms)](map(fun entry=>cv_name(B.ms_cvT(fst entry)))entries)fe next final First Rest).
Qed.
Theorem members p entries fe:
 (forall entry,In entry entries->In(fst entry)(B.bs_members p))->
 Yields(checkBlockTables p entries fe)(Changes(B.memberNames p)fe).
Proof.
 intro Members;eapply mono;[apply tables|intros next[Consts Tables]];split;[exact Consts|].
 intros t InT;destruct(Tables t InT)as[Old|Name];[left;exact Old|right].
 apply in_map_iff in Name as[entry[<- InEntry]];unfold B.memberNames;apply in_map_iff;exists(fst entry);split;[reflexivity|apply Members;exact InEntry].
Qed.
End CachedTableOrigins.
Print Assumptions CachedTableOrigins.tables.
Print Assumptions CachedTableOrigins.members.
