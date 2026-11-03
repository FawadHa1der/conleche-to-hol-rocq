(** Flat positivity leaves the walk state unchanged. Consequently each
    accepted constructor contributes exactly its restored retained normal
    form to the table later read by the recursor generator. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FlatPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module FlatStateTable.
Import BlockInstallation BlockPositivity FlatPositivity.
Theorem nestPos_state:forall ops env ctx fuel prog dep kb e st kind nf st',
  nestPos ops env ctx fuel prog dep kb e st=ret(kind,(nf,st'))->kindFlat kind=true->st'=st.
Proof.
  intros ops env ctx fuel;induction fuel as[|fuel ih];intros prog dep kb e st kind nf st' hr hk;[discriminate|].
  cbn[nestPos]in hr;apply bind_ok in hr as[w[hw hr]].
  destruct(nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))w)eqn:ho;cbn[negb]in hr.
  - destruct w.
    all:try match type of hr with context[getAppFn ?w]=>
      change(nestLeaf ops env ctx(nestPos ops env ctx fuel)prog dep kb w st=ret(kind,(nf,st')))in hr;
      destruct(nestLeaf_flat _ _ _ _ _ _ _ _ _ _ _ _ hr hk)
        as[i[ty[h[hhead[hh[ha[har[hi[he[hn hst]]]]]]]]]];exact hst end.
    apply bind_ok in hr as[[] [ha hr]];apply bind_ok in hr as[[kin[body st1]][hb hr]];inversion hr;subst kind nf st'.
    exact(ih prog(S dep)(S kb)_ st kin body st1 hb hk).
  - inversion hr;reflexivity.
Qed.
Theorem nestFields_state:forall rec,
  (forall prog dep kb e st kind nf st',rec prog dep kb e st=ret(kind,(nf,st'))->kindFlat kind=true->st'=st)->
  forall prog base n j e st kinds nds rest st',
  nestFields rec prog base n j e st=ret(kinds,(nds,(rest,st')))->forallb kindFlat kinds=true->st'=st.
Proof.
  intros rec hr prog base n;induction n;intros j e st kinds nds rest st' hf hk;cbn[nestFields]in hf.
  - inversion hf;reflexivity.
  - destruct e;try discriminate;apply bind_ok in hf as[[kind[nf st0]][hfield hf]];
      apply bind_ok in hf as[[ks[ns[tail st1]]][hrest hf]];inversion hf;subst kinds nds rest st'.
    apply andb_true_iff in hk as[hk hks];rewrite(IHn(S j)_ st0 _ _ _ st1 hrest hks);exact(hr _ _ _ _ _ _ _ _ hfield hk).
Qed.
Definition entry ctx prog us ds(ca:ConstantVal*nat)(out:list NestFieldKind*Expr):=mkNestCtorNf(cv_name(fst ca))us
  (map(replaceFVars(nestHoleImg ctx prog))ds)(replaceFVars(nestHoleImg ctx prog)(snd out)).
Fixpoint entries ctx prog us ds(cs:list(ConstantVal*nat))(outs:list(list NestFieldKind*Expr)):=match cs,outs with
  |ca::cs,out::outs=>entry ctx prog us ds ca out::entries ctx prog us ds cs outs|_,_=>[]end.
Definition appendEntries st es:=mkNestState(stateKeys st)(stateActive st)(stateCtorNfs st++es).
Theorem nestCtors_state:forall ctx ops env rec,
  (forall crest prog dep kb e st kind nf st',rec crest prog dep kb e st=ret(kind,(nf,st'))->kindFlat kind=true->st'=st)->
  forall prog hi us ds names holes cs st outs st',
  nestCtors ctx ops env rec prog hi us ds names holes cs st=ret(outs,st')->
  forallb(fun out=>forallb kindFlat(fst out))outs=true->
  st'=appendEntries st(entries ctx prog us ds cs outs).
Proof.
  intros ctx ops env rec hr prog hi us ds names holes cs;induction cs as[|[cv nf]cs ih];intros st outs st' hc hk;cbn[nestCtors]in hc.
  - inversion hc;subst outs st';destruct st;unfold appendEntries;cbn[entries stateKeys stateActive stateCtorNfs];rewrite app_nil_r;reflexivity.
  - apply bind_ok in hc as[[] [hnd hc]];apply bind_ok in hc as[crest[hcrest hc]];
      apply bind_ok in hc as[ty[ht hc]];apply bind_ok in hc as[u[hu hc]];
      apply bind_ok in hc as[[ks[nds[cur st0]]][hf hc]];apply bind_ok in hc as[[] [hd hc]];
      apply bind_ok in hc as[[] [hret hc]];apply bind_ok in hc as[[os st1][hcs hc]];inversion hc;subst outs st'.
    apply andb_true_iff in hk as[hk hks];cbn[fst]in hk.
    assert(hst:st0=st)by(exact(nestFields_state(rec crest)(hr crest)prog hi nf 0 crest st ks nds cur st0 hf hk));subst st0.
    rewrite(ih _ os st1 hcs hks);unfold appendEntries;cbn[entries entry fst snd stateKeys stateActive stateCtorNfs].
    rewrite <-app_assoc;reflexivity.
Qed.
Fixpoint rootEntries ctx(css:list(list(ConstantVal*nat)))(outss:list(list(list NestFieldKind*Expr))):=match css,outss with
  |cs::css,outs::outss=>entries ctx[](map LParam(ctxLps ctx))(ctxParams ctx)cs outs++rootEntries ctx css outss
  |_,_=>[]end.
Theorem nestRoot_state:forall ops env ctx holes css st outs st',
  nestRoot ops env ctx holes css st=ret(outs,st')->forallb(forallb(fun out=>forallb kindFlat(fst out)))outs=true->
  st'=appendEntries st(rootEntries ctx css outs).
Proof.
  intros ops env ctx holes css;induction css as[|cs css ih];intros st outs st' hr hk;cbn[nestRoot]in hr.
  - inversion hr;subst outs st';destruct st;unfold appendEntries;cbn[rootEntries stateKeys stateActive stateCtorNfs];rewrite app_nil_r;reflexivity.
  - apply bind_ok in hr as[[os st0][hc hr]];apply bind_ok in hr as[[oss st1][hcs hr]];inversion hr;subst outs st'.
    apply andb_true_iff in hk as[hk hks].
    pose proof(nestCtors_state ctx ops env(fun crest=>nestPos ops env ctx(whnfWalkFuel crest))
      (fun crest=>nestPos_state ops env ctx(whnfWalkFuel crest))[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs st os st0 hc hk)as he.
    rewrite(ih st0 oss st1 hcs hks),he;unfold appendEntries;cbn[rootEntries stateKeys stateActive stateCtorNfs];rewrite app_assoc;reflexivity.
Qed.
Theorem entries_nth:forall ctx prog us ds cs outs,length cs=length outs->forall j ca out,
  nth_error cs j=Some ca->nth_error outs j=Some out->nth_error(entries ctx prog us ds cs outs)j=Some(entry ctx prog us ds ca out).
Proof.
  intros ctx prog us ds cs;induction cs as[|ca cs ih];intros[|out outs]hl[|j]ca0 out0 hc ho;simpl in *;try discriminate;
    [inversion hc;inversion ho;subst;reflexivity|apply ih;[lia|exact hc|exact ho]].
Qed.
End FlatStateTable.
Print Assumptions FlatStateTable.nestRoot_state.
