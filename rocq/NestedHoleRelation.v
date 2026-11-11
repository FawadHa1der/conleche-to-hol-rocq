(** ContFrame's structural relation operations. Hole coordinates follow
    the actual root list and reversed nested stack, including arbitrary
    cached-frame truncation. New-hole comparisons are supplied by the
    stored family order, not by an interpretation of free variables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockPositivity HoleMono FlatPosMono.
Import ListNotations.
Unset Implicit Arguments.
Module NestedHoleRelation.
Import BlockPositivity.
Section Relations.
Context{V:Type}{ST:SetTheory V}.
Definition drop(n:nat)(r:@HoleMonotonicity.FrameRel V):@HoleMonotonicity.FrameRel V:=fun s s'=>
  exists rho rho',r rho rho'/\s=(fun i=>rho(i+n))/\s'=(fun i=>rho'(i+n)).
Theorem truncate:forall ctx prog d h r,
  hiAt ctx(length prog)<=h->h<=d->FlatPositivityMono.HoleFrame ctx prog d r->
  FlatPositivityMono.HoleFrame ctx prog h(drop(d-h)r).
Proof.
  intros ctx prog d h r holes depth[agree order];split.
  - intros s s'[rho[rho'[rel[-> ->]]]]i outside.
    apply(agree rho rho' rel(i+(d-h)));intro inside;apply outside.
    unfold HoleMonotonicity.closedHoles in *;lia.
  - intros i key found rho rho'[a[b[rel[-> ->]]]]xs count.
    pose proof(FlatPositivityMono.nestHoleAt_bounds ctx prog i key found)as[lo hi].
    replace(h-1-i+(d-h))with(d-1-i)by lia.
    exact(order i key found a b rel xs count).
Qed.
Lemma cons_high:forall(xs:list V)rho i,
  HoleMonotonicity.consList xs rho(i+length xs)=rho i.
Proof.
  induction xs;intros rho i;[cbn;rewrite Nat.add_0_r;reflexivity|].
  cbn[HoleMonotonicity.consList length];replace(i+S(length xs))with(S i+length xs)by lia.
  rewrite IHxs;reflexivity.
Qed.
Lemma cons_low:forall(xs:list V)rho i v,nth_error xs i=Some v->
  HoleMonotonicity.consList xs rho(length xs-1-i)=v.
Proof.
  induction xs as[|x xs IH];intros rho[|i]v found;try discriminate.
  - cbn[nth_error]in found;inversion found;subst v.
    cbn[HoleMonotonicity.consList length];replace(S(length xs)-1-0)with(0+length xs)by lia.
    rewrite cons_high;reflexivity.
  - cbn[nth_error]in found;cbn[HoleMonotonicity.consList length].
    replace(S(length xs)-1-S i)with(length xs-1-i)by lia;apply IH;exact found.
Qed.
Lemma cons_after:forall(xs:list V)rho i,length xs<=i->
  HoleMonotonicity.consList xs rho i=rho(i-length xs).
Proof.
  intros xs rho i bound;replace i with((i-length xs)+length xs)at 1 by lia;apply cons_high.
Qed.
Definition extend(r:@HoleMonotonicity.FrameRel V)(small large:(nat->V)->(nat->V)->list V):@HoleMonotonicity.FrameRel V:=
  fun s s'=>exists rho rho',r rho rho'/\s=HoleMonotonicity.consList(small rho rho')rho/\
    s'=HoleMonotonicity.consList(large rho rho')rho'.
Theorem append:forall ctx prog r news small large,
  FlatPositivityMono.HoleFrame ctx prog(hiAt ctx(length prog))r->
  (forall rho rho',length(small rho rho')=length news)->
  (forall rho rho',length(large rho rho')=length news)->
  (forall rho rho',r rho rho'->forall i key,nth_error news i=Some key->forall xs,
    length xs=nestArity ctx(keyName(holeKey key))-length(keyArgs(holeKey key))->
    HoleMonotonicity.SubsetV
      (SpineModel.apps(nth i(small rho rho')pt)xs)
      (SpineModel.apps(nth i(large rho rho')pt)xs))->
  FlatPositivityMono.HoleFrame ctx(rev news++prog)(hiAt ctx(length prog)+length news)(extend r small large).
Proof.
  intros ctx prog r news small large[agree order]ls ll fresh;split.
  - intros s s'[rho[rho'[rel[-> ->]]]]i outside.
    assert(high:length news<=i).
    { destruct(le_dec(length news)i);[assumption|exfalso;apply outside].
      unfold HoleMonotonicity.closedHoles,hiAt;rewrite length_app,length_rev;lia. }
    rewrite!cons_after by(rewrite ?ls,?ll;lia).
    rewrite ls,ll;apply(agree rho rho' rel(i-length news));intro inside;apply outside.
    unfold HoleMonotonicity.closedHoles,hiAt in *;rewrite length_app,length_rev;lia.
  - intros i key found rho rho'[a[b[rel[-> ->]]]]xs count.
    unfold nestHoleAt in found;destruct(ctxNumParams ctx<=?i)eqn:lower;[apply Nat.leb_le in lower|discriminate].
    rewrite rev_app_distr,rev_involutive,app_assoc in found.
    destruct(lt_dec(i-ctxNumParams ctx)(length(rootHoles ctx++rev prog)))as[old|new].
    + rewrite nth_error_app1 in found by exact old.
      assert(prior:nestHoleAt ctx prog i=Some key).
      { unfold nestHoleAt;assert(test:(ctxNumParams ctx<=?i)=true)by(apply Nat.leb_le;exact lower).
        rewrite test;exact found. }
      assert(below:i<hiAt ctx(length prog)).
      { unfold rootHoles in old;rewrite length_app,length_map,length_rev in old;unfold hiAt;lia. }
      replace(hiAt ctx(length prog)+length news-1-i)with((hiAt ctx(length prog)-1-i)+length(small a b))at 1 by(rewrite ls;lia).
      rewrite(cons_high(small a b)a(hiAt ctx(length prog)-1-i)).
      replace(hiAt ctx(length prog)+length news-1-i)with((hiAt ctx(length prog)-1-i)+length(large a b))at 1 by(rewrite ll;lia).
      rewrite(cons_high(large a b)b(hiAt ctx(length prog)-1-i));exact(order i key prior a b rel xs count).
    + rewrite nth_error_app2 in found by lia.
      assert(len:length(rootHoles ctx++rev prog)=length(ctxNames ctx)+length prog).
      { unfold rootHoles;rewrite length_app,length_map,length_rev;reflexivity. }
      rewrite len in found;set(p:=i-ctxNumParams ctx-(length(ctxNames ctx)+length prog))in *.
      assert(bound:p<length news)by(apply nth_error_Some;rewrite found;discriminate).
      assert(small_at:nth_error(small a b)p=Some(nth p(small a b)pt)).
      { apply nth_error_nth';rewrite ls;exact bound. }
      assert(large_at:nth_error(large a b)p=Some(nth p(large a b)pt)).
      { apply nth_error_nth';rewrite ll;exact bound. }
      replace(hiAt ctx(length prog)+length news-1-i)with(length(small a b)-1-p)at 1 by(unfold p,hiAt;rewrite ls,len in *;lia).
      rewrite(cons_low _ _ _ _ small_at).
      replace(hiAt ctx(length prog)+length news-1-i)with(length(large a b)-1-p)at 1 by(unfold p,hiAt;rewrite ll,len in *;lia).
      rewrite(cons_low _ _ _ _ large_at);exact(fresh a b rel p key found xs count).
Qed.
End Relations.
End NestedHoleRelation.
Print Assumptions NestedHoleRelation.truncate.
Print Assumptions NestedHoleRelation.append.
