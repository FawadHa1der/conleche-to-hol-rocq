(** Parameter specialization preserves the exact residual index arity
    of a raw Pi telescope ending in a sort. This is a syntax theorem;
    semantic Pi values are never inverted. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity SpecializedTelescopeDomains.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeInstantiationShape.
Import BlockInstallation BlockPositivity.
Lemma prefix:forall fs leaf,InductiveBlocks.stripPis(length fs)(InductiveBlocks.mkPis fs leaf)=Some(fs,leaf).
Proof. induction fs;intros;cbn[InductiveBlocks.stripPis InductiveBlocks.mkPis length];[reflexivity|rewrite IHfs;reflexivity]. Qed.
Lemma append:forall fs gs leaf,InductiveBlocks.mkPis(fs++gs)leaf=InductiveBlocks.mkPis fs(InductiveBlocks.mkPis gs leaf).
Proof. induction fs;intros;cbn[List.app InductiveBlocks.mkPis];[reflexivity|rewrite IHfs;reflexivity]. Qed.
Lemma levels:forall fs leaf ks us,instantiateLevels ks us(InductiveBlocks.mkPis fs leaf)=
  InductiveBlocks.mkPis(map(instantiateLevels ks us)fs)(instantiateLevels ks us leaf).
Proof. induction fs;intros;cbn[InductiveBlocks.mkPis instantiateLevels map];[reflexivity|rewrite IHfs;reflexivity]. Qed.
Lemma inst_fields_length:forall fs a k,length(SpecializedTelescopeDomains.instFields a k fs)=length fs.
Proof. induction fs;intros;cbn[SpecializedTelescopeDomains.instFields length];[reflexivity|rewrite IHfs;reflexivity]. Qed.
Lemma inst_fields_append:forall fs gs a k,SpecializedTelescopeDomains.instFields a k(fs++gs)=
  SpecializedTelescopeDomains.instFields a k fs++SpecializedTelescopeDomains.instFields a(k+length fs)gs.
Proof.
  induction fs;intros;cbn[List.app SpecializedTelescopeDomains.instFields length];[rewrite Nat.add_0_r;reflexivity|].
  rewrite IHfs;replace(S k+length fs)with(k+S(length fs))by lia;reflexivity.
Qed.
Lemma instantiated:forall fs leaf a k,instantiate1(InductiveBlocks.mkPis fs leaf)a k=
  InductiveBlocks.mkPis(SpecializedTelescopeDomains.instFields a k fs)(instantiate1 leaf a(k+length fs)).
Proof.
  induction fs;intros;cbn[InductiveBlocks.mkPis instantiate1 SpecializedTelescopeDomains.instFields length];
    [rewrite Nat.add_0_r;reflexivity|].
  rewrite IHfs;replace(S k+length fs)with(k+S(length fs))by lia;reflexivity.
Qed.
Theorem specialized:forall args ps fs s out,length args=length ps->
  instPisWith args(InductiveBlocks.mkPis(ps++fs)(ESort s))=Some out->
  exists gs,out=InductiveBlocks.mkPis gs(ESort s)/\length gs=length fs.
Proof.
  induction args as[|a args ih];intros[|p ps]fs s out count run;try discriminate.
  - cbn[List.app instPisWith]in run;inversion run;exists fs;auto.
  - cbn[List.app InductiveBlocks.mkPis instPisWith]in run.
    rewrite instantiated,inst_fields_append in run;cbn[instantiate1]in run.
    destruct(ih(SpecializedTelescopeDomains.instFields a 0 ps)(SpecializedTelescopeDomains.instFields a(length ps)fs)s out
      ltac:(rewrite inst_fields_length;cbn[length]in count;lia)run)as[gs[equal size]].
    exists gs;split;[exact equal|rewrite inst_fields_length in size;exact size].
Qed.
End TelescopeInstantiationShape.
Print Assumptions TelescopeInstantiationShape.specialized.
