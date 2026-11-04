(** Complete CSOK preservation for the exact memo wrappers. Miss insertion
    uses the body's successor map and depth-independent source-knot backing. *)
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CoreReduction CoreKnot SourceFrame SourceScopes SourceProjectionFrames
  SourceKnotDepth CachedMap CachedState CachedEntry CachedInvariant CachedFramedCalls CachedStoredFrames CachedIotaFrames.
Unset Implicit Arguments.
Module CachedMemoInvariant.
Import BlockInstallation SourceFrame CachedState CachedEntry CachedInvariant.
Lemma mode_unary:forall mode env field mm mp,ModeOK mode env mm ->CachedMap.Valid(UnaryBacked mode env field)mp ->ModeOK mode env(putMode field mm mp).
Proof.
  intros mode env field mm mp hm hp;constructor.
  - intro f;destruct field,f;cbn[putMode getMode];try exact hp;apply(unaryOK _ _ _ hm).
  - destruct field;exact(boolOK _ _ _ hm).
Qed.
Lemma mode_bool:forall mode env mm mp,ModeOK mode env mm ->CachedMap.Valid(BoolBacked mode env)mp ->ModeOK mode env(putBool mm mp).
Proof.
  intros;constructor;[intros[];apply(unaryOK _ _ _ H)|exact H0].
Qed.
Lemma unary_put:forall mode env field s e v,CSOK mode env s ->UnaryBacked mode env field e v ->
  CSOK mode env(setUnary field s(CachedMap.put expr_eq_dec(getUnary field s)e v)).
Proof.
  intros mode env field s e v hs hb;unfold setUnary;apply modes;[exact hs| |exact(eager _ _ _ hs)].
  apply mode_unary;[exact(plain _ _ _ hs)|apply CachedMap.put_valid;[exact(unaryOK _ _ _(plain _ _ _ hs)field)|exact hb]].
Qed.
Lemma bool_put:forall mode env s a b v,CSOK mode env s ->BoolBacked mode env(a,b)v ->
  CSOK mode env(setBool s(CachedMap.put exprPairDec(getBool s)(a,b)v)).
Proof.
  intros mode env s a b v hs hb;unfold setBool;apply modes;[exact hs| |exact(eager _ _ _ hs)].
  apply mode_bool;[exact(plain _ _ _ hs)|apply CachedMap.put_valid;[exact(boolOK _ _ _(plain _ _ _ hs))|exact hb]].
Qed.
Section Simulation.
Variable env:Env.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis rules_scope:CachedStoredFrames.RulesScope env.
Hypothesis rhs_scope:CachedIotaFrames.RhsScope env.
Hypothesis projections:SourceProjectionFrames.Scoped env.
Theorem unary:forall mode field f,
  (forall s d e v post,CSOK mode env s ->Frame d e ->f d e s=ret(v,post) ->
    CSOK mode env post /\exists fuel,unaryCall field(CoreKnot.pureKnot mode fuel)env d e=ret v) ->
  CachedFramedCalls.Unary mode env field(memoEI field f).
Proof.
  intros mode field f body s d e hs he v out hr;unfold memoEI in hr.
  destruct(CachedMap.get expr_eq_dec(getUnary field s)e)as[w|]eqn:hget.
  - inversion hr;subst w out.
    destruct(unary_hit mode env(modeMemos s)field e v(plain _ _ _ hs)hget)as[fuel hback].
    pose proof(hback d(proj1 he))as hp;split;[exact hs|split;[|exists fuel;exact hp]].
    exact(SourceKnotDepth.unary_frames env scopes rhs_scope projections field mode fuel d e v he hp).
  - apply bind_ok in hr as[[w post][hbody hr]];cbn[fst snd]in hr;rewrite set_set in hr;inversion hr;subst w out.
    destruct(body s d e v post hs he hbody)as[hp[fuel hrp]].
    split;[apply unary_put;[exact hp|eapply SourceKnotDepth.unary_backed;[exact scopes|exact rules_scope|exact rhs_scope|exact projections|exact he|exact hrp]]|].
    split;[exact(SourceKnotDepth.unary_frames env scopes rhs_scope projections field mode fuel d e v he hrp)|exists fuel;exact hrp].
Qed.
Theorem boolean:forall mode f,
  (forall s d a b v post,CSOK mode env s ->Frame d a ->Frame d b ->f d a b s=ret(v,post) ->
    CSOK mode env post /\exists fuel,CoreReduction.defeq(CoreKnot.pureKnot mode fuel)env d a b=ret v) ->
  CachedFramedCalls.Binary mode env false(memoBI f).
Proof.
  intros mode f body s d a b hs ha hb v out hr;unfold memoBI in hr.
  destruct(CachedMap.get exprPairDec(getBool s)(a,b))as[w|]eqn:hget.
  - inversion hr;subst w out;split;[exact hs|].
    destruct(bool_hit mode env(modeMemos s)a b v(plain _ _ _ hs)hget)as[fuel hback];exists fuel;exact(hback d(proj1 ha)(proj1 hb)).
  - apply bind_ok in hr as[[w post][hbody hr]];cbn[fst snd]in hr;rewrite bool_set_set in hr;inversion hr;subst w out.
    destruct(body s d a b v post hs ha hb hbody)as[hp[fuel hrp]];split;[|exists fuel;exact hrp].
    apply bool_put;[exact hp|eapply SourceKnotDepth.bool_backed;[exact scopes|exact rules_scope|exact rhs_scope|exact projections|exact ha|exact hb|exact hrp]].
Qed.
End Simulation.
End CachedMemoInvariant.
Print Assumptions CachedMemoInvariant.unary.
Print Assumptions CachedMemoInvariant.boolean.
