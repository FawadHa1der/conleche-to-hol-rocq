(** Value-level multi-threaded take/put protocol from the pinned Lean
    runtime. The exchanges are atomic steps. Get's reference-count
    increment is an explicit value-preserving step; allocation, pointer
    ownership and the native implementation of atomics remain separate. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
Unset Implicit Arguments.
Module SourceRefProtocol.
Inductive Phase:=Idle|WaitingGet|WaitingModify(f:nat->nat*nat)
 |HeldGet(value:nat)(duplicated:bool)|HeldModify(f:nat->nat*nat)(value:nat)|Returned(value:nat).
Record State:=mkState{cell:option nat;threads:nat->Phase}.
Definition owned p:=match p with HeldGet v _|HeldModify _ v=>Some v|_=>None end.
Definition replace(ts:nat->Phase)w p:=fun j=>if j=?w then p else ts j.
Definition update s w p:=mkState(cell s)(replace(threads s)w p).
Definition initial v:=mkState(Some v)(fun _=>Idle).
Definition Good value s:=match cell s with
 |Some stored=>stored=value /\ forall w,owned(threads s w)=None
 |None=>exists w,owned(threads s w)=Some value /\ forall j,j<>w->owned(threads s j)=None end.
Inductive Event:=Silent|Read(w value:nat)|Modify(w old result new:nat).
Definition tick w s:option(State*Event):=match threads s w with
 |Idle|Returned _=>None
 |WaitingGet=>match cell s with
   |None=>Some(s,Silent)
   |Some v=>Some(mkState None(replace(threads s)w(HeldGet v false)),Silent)end
 |WaitingModify f=>match cell s with
   |None=>Some(s,Silent)
   |Some v=>Some(mkState None(replace(threads s)w(HeldModify f v)),Silent)end
 |HeldGet v false=>Some(update s w(HeldGet v true),Silent)
 |HeldGet v true=>Some(mkState(Some v)(replace(threads s)w(Returned v)),Read w v)
 |HeldModify f v=>let answer:=f v in
   Some(mkState(Some(snd answer))(replace(threads s)w(Returned(fst answer))),Modify w v(fst answer)(snd answer))end.
Definition observe value event:=match event with
 |Silent=>Some value|Read _ v=>if v=?value then Some value else None
 |Modify _ old _ next=>if old=?value then Some next else None end.
Lemma same ts w p:replace ts w p w=p.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma other ts w p j:j<>w->replace ts w p j=ts j.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Lemma initial_good v:Good v(initial v).
Proof. split;[reflexivity|intro;reflexivity]. Qed.
Lemma owner value s w old:Good value s->owned(threads s w)=Some old->
 cell s=None /\ old=value /\ forall j,j<>w->owned(threads s j)=None.
Proof.
 intros Valid Own;unfold Good in Valid;destruct(cell s)as[v|]eqn:Cell.
 - destruct Valid as[_ Empty];rewrite Empty in Own;discriminate.
 - destruct Valid as[i[Held Others]].
   assert(Same:w=i).
   {destruct(Nat.eq_dec w i);[assumption|rewrite Others in Own by assumption;discriminate]. }
   subst i;rewrite Held in Own;injection Own;intro;subst old;repeat split;auto.
Qed.
Lemma acquire value s w p:Good value s->cell s=Some value->owned p=Some value->
 Good value(mkState None(replace(threads s)w p)).
Proof.
 intros Valid Cell Own;unfold Good in Valid;rewrite Cell in Valid;destruct Valid as[_ Empty].
 exists w;cbn[threads];split;[rewrite same;exact Own|intros j Different;rewrite other by exact Different;apply Empty].
Qed.
Lemma release value s w old new p:Good value s->owned(threads s w)=Some old->owned p=None->
 Good new(mkState(Some new)(replace(threads s)w p)).
Proof.
 intros Valid Own Empty;destruct(owner value s w old Valid Own)as[_[_ Others]].
 split;[reflexivity|intro j;cbn[threads];destruct(Nat.eq_dec j w)as[->|Different];
  [rewrite same;exact Empty|rewrite other by exact Different;apply Others;exact Different]].
Qed.
Lemma held_step value s w old p:Good value s->owned(threads s w)=Some old->owned p=Some old->
 Good value(update s w p).
Proof.
 intros Valid Own Next;destruct(owner value s w old Valid Own)as[Cell[Equal Others]];subst old.
 unfold Good,update;cbn[cell threads];rewrite Cell;exists w;split.
 - rewrite same;exact Next.
 - intros j Different;rewrite other by exact Different;apply Others;exact Different.
Qed.
Theorem refinement value s w out event:Good value s->tick w s=Some(out,event)->
 exists next,observe value event=Some next /\ Good next out.
Proof.
 intros Valid Run;unfold tick in Run;destruct(threads s w)as[| |f|v duplicated|f v|v]eqn:Thread;
 try discriminate.
 - destruct(cell s)as[v|]eqn:Cell;inversion Run;subst out event;exists value;split;[reflexivity| |reflexivity|exact Valid].
   assert(Equal:v=value)by(unfold Good in Valid;rewrite Cell in Valid;exact(proj1 Valid));subst v.
   apply acquire;[exact Valid|exact Cell|reflexivity].
 - destruct(cell s)as[v|]eqn:Cell;inversion Run;subst out event;exists value;split;[reflexivity| |reflexivity|exact Valid].
   assert(Equal:v=value)by(unfold Good in Valid;rewrite Cell in Valid;exact(proj1 Valid));subst v.
   apply acquire;[exact Valid|exact Cell|reflexivity].
 - assert(Own:owned(threads s w)=Some v)by(rewrite Thread;reflexivity).
   destruct duplicated;inversion Run;subst out event.
   + destruct(owner value s w v Valid Own)as[_[Equal _]];subst v.
     exists value;split;[unfold observe;rewrite Nat.eqb_refl;reflexivity|eapply release;[exact Valid|exact Own|reflexivity]].
   + exists value;split;[reflexivity|eapply held_step;[exact Valid|exact Own|reflexivity]].
 - assert(Own:owned(threads s w)=Some v)by(rewrite Thread;reflexivity).
   destruct(owner value s w v Valid Own)as[_[Equal _]];subst v;inversion Run;subst out event.
   exists(snd(f value));split;[unfold observe;rewrite Nat.eqb_refl;reflexivity|eapply release;[exact Valid|exact Own|reflexivity]].
Qed.
Theorem put_empty value s w:Good value s->
 (exists v,threads s w=HeldGet v true) \/ (exists f v,threads s w=HeldModify f v)->cell s=None.
Proof.
 intros Valid [[v Thread]|[f[v Thread]]];
 assert(Own:owned(threads s w)=Some v)by(rewrite Thread;reflexivity);
 exact(proj1(owner value s w v Valid Own)).
Qed.
End SourceRefProtocol.
Print Assumptions SourceRefProtocol.refinement.
Print Assumptions SourceRefProtocol.put_empty.
