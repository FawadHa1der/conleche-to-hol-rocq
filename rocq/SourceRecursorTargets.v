(** Every recursive target recovered from a checked framed positivity walk
    is an actual member index. This is a syntactic fact and requires no
    global semantic normalization law or inhabited prefix telescope. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatBlockAccess FlatFieldTelescope
  FieldPrefixTyping SourceFrame SourceFieldInvariants SourceFieldPath.
Unset Implicit Arguments.
Module SourceRecursorTargets.
Import BlockInstallation BlockPositivity.
Theorem checked:forall ops env ctx(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum),
  (forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf)->
  (forall m,m<length(ctxNames ctx)->forall d,In d(data m)->FlatBlockAccessibility.DatumChecked ops env ctx d)->
  (forall m,m<length(ctxNames ctx)->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d))->
  (forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m))->
  forall m d l kind t nf,m<length(ctxNames ctx)->In d(data m)->
  nth_error(FlatBlockAccessibility.datumKinds d)l=Some kind->FlatFieldTelescope.Targets kind t->
  nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->t<length(ctxNames ctx).
Proof.
  intros ops env ctx ids data hw hc hs ha m d l kind t nf hm hd hk ht hn.
  destruct(hc m hm d hd)as[hdr _].
  destruct(ConstructorFieldPrefixTyping.normal_indexed ops env ctx nil _ _ _ _ _ _ _ hdr l nf hn)as[a[kind'[hdom[hk' hf]]]].
  rewrite hk in hk';inversion hk';subst kind'.
  pose proof(SourceFieldInvariants.frames_nth _ _ l a
    (proj1(SourceFieldInvariants.fields_frames ops env hw ctx nil _ _ _ _ _ _ _ hdr(hs m hm d hd)))hdom)as hframe.
  exact(proj1(SourceFieldPath.checked ops env ctx hw _ _ _ _ _ hf hframe t ids ht ha)).
Qed.
End SourceRecursorTargets.
Print Assumptions SourceRecursorTargets.checked.
