(** Finite alignment facts used to feed the source constructor batch into
    the semantic installer. Default entries outside the finite block are
    empty; no choice function or independent datum family is postulated. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity
  FlatBlockAccess CtorDataExtraction FormerCheckFacts ConstructorGroupFacts.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorBatchFacts.
Import BlockInstallation BlockPositivity.
Lemma findNameIdx_nth:forall names,NoDup names->forall m,m<length names->
  InductiveBlocks.findNameIdx names(nth m names NAnon)=Some m.
Proof.
  intros names hn;induction hn;intros[|m]hm;cbn[length]in hm;try lia;cbn[InductiveBlocks.findNameIdx nth].
  - rewrite Name_eqb_refl;reflexivity.
  - assert(he:Name_eqb x(nth m l NAnon)=false).
    { apply Name_eqb_neq;intro he;apply H;rewrite he;apply nth_In;lia. }
    rewrite he,IHhn by lia;reflexivity.
Qed.
Lemma member_positions:forall ctx(css:list(list(ConstantVal*nat))),Name_nodup(ctxNames ctx)=true->length css=length(ctxNames ctx)->
  forall m,m<length css->InductiveBlocks.findNameIdx(ctxNames ctx)(nth m(ctxNames ctx)NAnon)=Some m.
Proof. intros ctx css hn hl m hm;apply findNameIdx_nth;[apply FormerCheckFacts.name_nodup_true;exact hn|lia]. Qed.
Lemma triple_right:forall X Y Z(p:X->Y->Z->Prop)xs ys zs,
  ConstructorDataExtraction.ListTriple p xs ys zs->forall z,In z zs->exists x y,In x xs /\ In y ys /\ p x y z.
Proof.
  intros X Y Z p xs ys zs ht;induction ht;intros z0 hz;[contradiction|].
  destruct hz as[<-|hz].
  - exists x,y;split;[left;reflexivity|split;[left;reflexivity|exact H]].
  - destruct(IHht z0 hz)as[x0[y0[hx[hy hp]]]];exists x0,y0;split;[right;exact hx|split;[right;exact hy|exact hp]].
Qed.
Section Data.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx)(holes:list Expr)
  (css:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))(ds:list(list FlatBlockAccessibility.CtorDatum)).
Hypothesis aligned:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))css outs ds.
Definition data m:=nth m ds [].
Definition outputs m:=nth m outs [].
Theorem group_matches:forall m cs,nth_error css m=Some cs->
  ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes)cs(outputs m)(data m).
Proof.
  intros m cs hc;destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ aligned m cs hc)as[os[zs[ho[hd hm]]]].
  unfold outputs,data;rewrite(nth_error_nth outs m [] ho),(nth_error_nth ds m [] hd);exact hm.
Qed.
Theorem data_checked:forall m d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d.
Proof.
  intros m d hd;unfold data in hd;destruct(nth_error ds m)as[zs|]eqn:hz.
  - rewrite(nth_error_nth ds m [] hz)in hd.
    destruct(triple_right _ _ _ _ _ _ _ aligned zs(nth_error_In ds m hz))as[cs[os[hc[ho ht]]]].
    destruct(triple_right _ _ _ _ _ _ _ ht d hd)as[ca[out[hca[hout hm]]]];exact(proj1 hm).
  - apply nth_error_None in hz;rewrite nth_overflow in hd by exact hz;contradiction.
Qed.
Theorem data_lengths:length ds=length css /\ length outs=length css.
Proof. destruct(ConstructorDataExtraction.triple_lengths _ _ _ _ _ _ _ aligned);lia. Qed.
End Data.
End ConstructorBatchFacts.
Print Assumptions ConstructorBatchFacts.data_checked.
