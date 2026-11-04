(** The exact pickSpec/frontSpec prelude pass from Frontend/Prepare.lean.
    It moves the stream's own declaration, synthesizing only absent prelude
    records. Ground hoisting is the subsequent separate pass. *)
From Stdlib Require Import Lists.List Bool.Bool Sorting.Permutation.
From ConLeche Require Import Syntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePrepareFront.
Definition key d:=hd NAnon(decl_names d).
Definition declares n d:=Name_mem n(decl_names d).
Fixpoint pick n ds:=match ds with
  | []=>(None,[])|d::rest=>if declares n d then(Some d,rest)else
      let '(chosen,rest'):=pick n rest in(chosen,d::rest')end.
Fixpoint front pre ds:=match pre with
  | []=>([],ds)|p::ps=>let '(chosen,ds'):=pick(key p)ds in
      let '(f,rest):=front ps ds' in((match chosen with Some d=>d|None=>p end)::f,rest)end.
Theorem pick_shape : forall ds n,match pick n ds with
  |(Some d,rest)=>Permutation ds(d::rest)|(None,rest)=>rest=ds end.
Proof.
  induction ds as[|d ds ih];intro n;[reflexivity|].
  cbn[pick];destruct(declares n d);[apply Permutation_refl|].
  specialize(ih n);destruct(pick n ds)as[[chosen|]rest].
  - eapply Permutation_trans;[apply perm_skip;exact ih|apply perm_swap].
  - rewrite ih;reflexivity.
Qed.
Theorem pick_first : forall ds n d rest,pick n ds=(Some d,rest) ->declares n d=true.
Proof.
  induction ds as[|x ds ih];intros n d rest h;[discriminate|].
  cbn[pick]in h;destruct(declares n x)eqn:hx;[inversion h;subst;exact hx|].
  destruct(pick n ds)as[[chosen|]tail]eqn:hp;[|discriminate];inversion h;subst.
  exact(ih n d tail hp).
Qed.
Theorem front_shape : forall pre ds,exists extra,
  Forall(fun d=>In d pre)extra /\Permutation(fst(front pre ds)++snd(front pre ds))(ds++extra).
Proof.
  induction pre as[|p ps ih];intro ds.
  - exists[];split;[constructor|cbn[front fst snd];rewrite app_nil_r;apply Permutation_refl].
  - cbn[front];pose proof(pick_shape ds(key p))as hp.
    destruct(pick(key p)ds)as[[chosen|]tail]eqn:hpick;
      destruct(ih tail)as[extra[he hperm]];destruct(front ps tail)as[f rest]eqn:hfront;cbn[fst snd]in hperm.
    + exists extra;split.
      * eapply Forall_impl;[|exact he];intros d hd;right;exact hd.
      * cbn[fst snd app];eapply Permutation_trans;[apply perm_skip;exact hperm|].
        change(Permutation((chosen::tail)++extra)(ds++extra)).
        apply Permutation_app_tail;apply Permutation_sym;exact hp.
    + exists(p::extra);split.
      * constructor;[left;reflexivity|].
        eapply Forall_impl;[|exact he];intros d hd;right;exact hd.
      * subst tail;cbn[fst snd app];eapply Permutation_trans;[apply perm_skip;exact hperm|].
        apply Permutation_middle.
Qed.
Theorem keeps : forall pre ds d,In d ds ->In d(fst(front pre ds)++snd(front pre ds)).
Proof.
  intros pre ds d hi;destruct(front_shape pre ds)as[extra[he hp]].
  eapply Permutation_in;[apply Permutation_sym;exact hp|apply in_or_app;left;exact hi].
Qed.
Theorem closed_property : forall(P:Declaration->Prop)pre ds,Forall P pre ->Forall P ds ->
  Forall P(fst(front pre ds)++snd(front pre ds)).
Proof.
  intros P pre ds hp hd;destruct(front_shape pre ds)as[extra[he hperm]].
  apply(Permutation_Forall (Permutation_sym hperm));apply Forall_app;split;[exact hd|].
  eapply Forall_impl;[|exact he];intros d hin;exact(proj1(Forall_forall P pre)hp d hin).
Qed.
End SourcePrepareFront.
Print Assumptions SourcePrepareFront.front_shape.
Print Assumptions SourcePrepareFront.keeps.
