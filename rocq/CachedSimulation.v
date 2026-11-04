(** Successful cached execution simulates the pure fueled family and keeps
    CSOK. These compositional lemmas retain the actual successor state; they
    do not assume that two calls use the same fuel witness. *)
From ConLeche Require Import Syntax BlockInstall CachedState CachedInvariant FueledComputations.
Unset Implicit Arguments.
Module CachedSimulation.
Import BlockInstallation CachedState CachedInvariant FueledComputations.
Definition Sim{A} mode env s(c:CheckCM A)(p:Fueled A):Prop:=
  forall v out,c s=ret(v,out) ->CSOK mode env out /\Runs p v.
Definition Effect{A} mode env s(P:A->Prop)(c:CheckCM A):Prop:=
  forall v out,c s=ret(v,out) ->CSOK mode env out /\P v.
Theorem return_sim:forall A mode env s(v:A),CSOK mode env s ->Sim mode env s(retC v)(pure v).
Proof. intros A mode env s v hs w out h;inversion h;subst;split;[exact hs|apply runs_pure]. Qed.
Theorem throw_sim:forall A mode env s error(p:Fueled A),Sim mode env s(fun _=>inl error)p.
Proof. intros A mode env s error p v out h;discriminate. Qed.
Theorem bind_sim:forall A B mode env s(c:CheckCM A)(f:A->CheckCM B)(p:Fueled A)(g:A->Fueled B),
  Sim mode env s c p ->
  (forall v post,c s=ret(v,post) ->Sim mode env post(f v)(g v)) ->
  Sim mode env s(bindC c f)(bindF p g).
Proof.
  intros A B mode env s c f p g hc hf v out h;unfold bindC in h.
  apply bind_ok in h as[[a post][ha hv]];cbn[fst snd]in hv.
  destruct(hc a post ha)as[hs hp];destruct(hf a post ha v out hv)as[ho hg].
  split;[exact ho|apply runs_bind;exists a;auto].
Qed.
Theorem effect_bind:forall A B mode env s(P:A->Prop)(c:CheckCM A)(f:A->CheckCM B)(p:Fueled B),
  Effect mode env s P c ->
  (forall v post,CSOK mode env post ->P v ->Sim mode env post(f v)p) ->
  Sim mode env s(bindC c f)p.
Proof.
  intros A B mode env s P c f p hc hf v out h;unfold bindC in h.
  apply bind_ok in h as[[a post][ha hv]];destruct(hc a post ha)as[hs hp];exact(hf a post hs hp v out hv).
Qed.
Theorem pure_effect:forall A mode env s(v:A)(P:A->Prop),CSOK mode env s ->P v ->Effect mode env s P(retC v).
Proof. intros A mode env s v P hs hp w out h;inversion h;subst;auto. Qed.
Theorem actual_result:forall A mode env s(c:CheckCM A)(p:Fueled A),Sim mode env s c p ->
  forall v out,c s=ret(v,out) ->exists fuel,atFuel p fuel=ret v /\CSOK mode env out.
Proof. intros A mode env s c p hs v out hr;destruct(hs v out hr)as[hc[f hf]];exists f;auto. Qed.
End CachedSimulation.
Print Assumptions CachedSimulation.bind_sim.
Print Assumptions CachedSimulation.actual_result.
