(** Full-arity application of a curried hole with extendible fitting
    prefixes cannot be the proof point when its fitted leaves are types.
    An element then forces the actual index spine to fit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  SpineModel HoleMono HoleFrame.
Import ListNotations.
Unset Implicit Arguments.
Module HoleSpineLanding.
Section Landing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition Extends rho fields xs:=forall k,
  HoleMonotonicity.SpineFit cval env phi rho(firstn k fields)(firstn k xs)->
  exists ws,HoleMonotonicity.SpineFit cval env phi rho fields ws /\firstn k ws=firstn k xs.
Theorem nonpoint:forall fields rho xs g,
  (forall ws,HoleMonotonicity.SpineFit cval env phi rho fields ws->g ws<>P.pt C M)->
  length xs=length fields->Extends rho fields xs->
  SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi rho fields g)xs<>P.pt C M.
Proof.
  induction fields as[|a fields IH];intros rho[|x xs]g leaves size extends;cbn[length]in size;try discriminate.
  - exact(leaves[]I).
  - destruct(extends 0 I)as[ws[fit prefix]].
    destruct ws as[|w ws];[contradiction|];destruct fit as[inside fitted].
    assert(head:lamV(interp cval env phi rho a)(fun x=>MemberHoleFrames.holeFam C M H cval env phi(push x rho)fields(fun ys=>g(x::ys)))<>P.pt C M).
    { apply(@lamV_ne_pt_of V ST _ _ w inside);intro point.
      pose proof(MemberHoleFrames.holeFam_app C M H cval env phi fields(push w rho)ws(fun ys=>g(w::ys))fitted)as read.
      unfold ST in *;rewrite point,SpineModel.apps_pt in read;exact(leaves(w::ws)(conj inside fitted)(eq_sym read)). }
    cbn[MemberHoleFrames.holeFam SpineModel.apps].
    destruct(P.decide M(P.mem C x(interp cval env phi rho a)))as[member|outside].
    + rewrite(@app_lamV V ST _ _ x member);apply IH;[intros ys fit';apply(leaves(x::ys));exact(conj member fit')|lia|].
      intros k fitting;destruct(extends(S k)(conj member fitting))as[more[morefit same]].
      destruct more as[|v more];[contradiction|];cbn[firstn]in same;injection same as vx tail;subst v.
      exists more;exact(conj(proj2 morefit)tail).
    + change(SpineModel.apps(lamV(interp cval env phi rho a)(fun v=>MemberHoleFrames.holeFam C M H cval env phi(push v rho)fields(fun ys=>g(v::ys))))(x::xs)<>P.pt C M).
      change(SpineModel.apps(app(lamV(interp cval env phi rho a)(fun v=>MemberHoleFrames.holeFam C M H cval env phi(push v rho)fields(fun ys=>g(v::ys))))x)xs<>P.pt C M).
      rewrite(@lamV_eq_graph V ST _ _ head).
      change(SpineModel.apps(P.app C M(P.graph C(fun v=>MemberHoleFrames.holeFam C M H cval env phi(push v rho)fields(fun ys=>g(v::ys)))
        (interp cval env phi rho a))x)xs<>P.pt C M).
      rewrite(MemberHoleFrames.app_graph_off C M H _ _ _ outside).
      change(SpineModel.apps(P.empty C M)xs<>P.pt C M).
      intro impossible;exact(P.pt_ne_empty M H(eq_trans(eq_sym impossible)(MemberHoleFrames.apps_empty C M H xs))).
Qed.
Theorem member:forall fields rho xs g,length xs=length fields->
  SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi rho fields g)xs<>P.pt C M->forall y,
  P.mem C y(SpineModel.apps(MemberHoleFrames.holeFam C M H cval env phi rho fields g)xs)->
  HoleMonotonicity.SpineFit cval env phi rho fields xs /\P.mem C y(g xs).
Proof.
  intros fields rho xs g size nonpoint y inside.
  destruct(MemberHoleFrames.holeFam_full C M H cval env phi fields rho xs g size)as[[fit reading]|[notfit[empty|point]]].
  - split;[exact fit|rewrite <-reading;exact inside].
  - exact(False_rect _ (P.not_mem_empty M H y (eq_rect _ (P.mem C y) inside _ empty))).
  - exact(False_rect _ (nonpoint point)).
Qed.
End Landing.
End HoleSpineLanding.
Print Assumptions HoleSpineLanding.nonpoint.
Print Assumptions HoleSpineLanding.member.
