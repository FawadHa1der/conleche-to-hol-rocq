(** Exact deferred prefix reads when later blocks install projection
    tables. New tables may differ physically; their lookup on old visible
    names must be unchanged. This is stronger than projection retention:
    it also preserves a previously missing table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexPrefix SourceIndexOverlay SourceEnvironmentPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneralPrefix.
Record Extends(old next:Env):Prop:=mkExtends{
  suffix:exists added,env_consts next=added++env_consts old;
  retained:forall n ci,Env_find old n=Some ci->Env_find next n=Some ci;
  tables:forall n ci,Env_find old n=Some ci->find_table(env_tables next)n=find_table(env_tables old)n
}.
Theorem reflexive:forall env,Extends env env.
Proof. intro;constructor;[exists[];reflexivity|auto|auto]. Qed.
Theorem transitive:forall a b c,Extends a b->Extends b c->Extends a c.
Proof.
  intros a b c hab hbc;constructor.
  - destruct(suffix a b hab)as[x hx];destruct(suffix b c hbc)as[y hy];exists(y++x);rewrite hy,hx,app_assoc;reflexivity.
  - intros;apply(retained b c hbc);apply(retained a b hab);assumption.
  - intros n ci hf;rewrite(tables b c hbc n ci(retained a b hab n ci hf));exact(tables a b hab n ci hf).
Qed.
Theorem cons:forall env ci,Env_find env(ci_name ci)=None->Extends env(mkEnv(ci::env_consts env)(env_tables env)).
Proof.
  intros env ci fresh;constructor;[exists[ci];reflexivity| |intros;reflexivity].
  intros n found hf;unfold Env_find;cbn[env_consts find_const];destruct(Name_eqb(ci_name ci)n)eqn:hn.
  - apply Name_eqb_eq in hn;subst n;rewrite fresh in hf;discriminate.
  - exact hf.
Qed.
Lemma old_prefix:forall old final,Extends old final->
  env_consts(SourceIndexPrefix.prefix final(length(env_consts old)))=env_consts old.
Proof.
  intros old final h;destruct(suffix old final h)as[added he];unfold SourceIndexPrefix.prefix;cbn[env_consts].
  rewrite he,length_app;replace(length added+length(env_consts old)-length(env_consts old))with(length added)by lia.
  rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.
Theorem indexed_lookup:forall old final,Extends old final->SourceEnvironmentPrefix.Unique final->forall n,
  SourceIndex.find(SourceIndex.restrictTo(SourceIndex.make final)(length(env_consts old)))n=Env_find old n.
Proof. intros;rewrite SourceIndexPrefix.find_prefix by exact H0;unfold Env_find;rewrite(old_prefix old final H);reflexivity. Qed.
Theorem indexed_table:forall old final,Extends old final->SourceEnvironmentPrefix.Unique final->forall n,
  SourceIndex.findTable(SourceIndex.restrictTo(SourceIndex.make final)(length(env_consts old)))n=Env_findTable old n.
Proof.
  intros old final h hu n;unfold SourceIndex.findTable,Env_findTable;rewrite(indexed_lookup old final h hu n).
  destruct(Env_find old n)as[ci|]eqn:hf;[|reflexivity].
  unfold SourceIndex.rawTable,SourceIndex.restrictTo,SourceIndex.make;rewrite SourceIndex.build_spec;
    cbn[SourceIndex.tableIndex];exact(tables old final h n ci hf).
Qed.
Theorem indexed_projection:forall old final,Extends old final->SourceEnvironmentPrefix.Unique final->forall n i,
  SourceIndex.findProj(SourceIndex.restrictTo(SourceIndex.make final)(length(env_consts old)))n i=Env_findProj old n i.
Proof. intros;unfold SourceIndex.findProj,Env_findProj;rewrite indexed_table by assumption;reflexivity. Qed.
Lemma prefix_retained:forall old next,SourceEnvironmentPrefix.Extends old next->SourceEnvironmentPrefix.Unique next->
  forall n ci,Env_find old n=Some ci->Env_find next n=Some ci.
Proof.
  intros old next[added he]hu n ci hf;subst next.
  unfold SourceEnvironmentPrefix.Unique in hu;cbn[env_consts]in hu;rewrite map_app in hu.
  assert(habs:~In n(map ci_name added)).
  { destruct(@Env_find_In old n ci hf)as[hin hn];intro ha.
    assert(hcross:forall x,In x(map ci_name added)->~In x(map ci_name(env_consts old))).
    { clear -hu;revert hu;induction added as[|a added ih];cbn[map app];intros hu x hx hb;[contradiction|].
      inversion hu as[|z zs hz ht];subst;destruct hx as[hx|hx].
      - subst x;apply hz;apply in_or_app;right;exact hb.
      - exact(ih ht x hx hb). }
    apply(hcross n ha);rewrite <-hn;apply in_map;exact hin. }
  unfold Env_find;cbn[env_consts];rewrite SourceIndexOverlay.find_append,SourceIndexPrefix.absent by exact habs;exact hf.
Qed.
Theorem constant_only:forall old next,SourceEnvironmentPrefix.Extends old next->SourceEnvironmentPrefix.Unique next->Extends old next.
Proof.
  intros old next he hu;constructor.
  - destruct he as[added ->];exists added;reflexivity.
  - exact(prefix_retained old next he hu).
  - destruct he as[added ->];intros;reflexivity.
Qed.
End SourceGeneralPrefix.
Print Assumptions SourceGeneralPrefix.indexed_projection.
