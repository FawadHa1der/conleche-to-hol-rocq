(** The source integer-division owner slices join to the entire page interval. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsPageBuild ExportRoundsPageSlices.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsPagePartition.
Definition cut p0 count owners j:=p0+j*count/owners.
Fixpoint join A(f:nat->list A)n:=match n with 0=>[]|S n=>join A f n++f n end.
Lemma join_ext A(f g:nat->list A)n:(forall i,f i=g i)->join A f n=join A g n.
Proof. intro Point;induction n;[reflexivity|cbn[join];rewrite IHn,Point;reflexivity]. Qed.
Lemma seq_snoc n:forall start,seq start(S n)=seq start n++[start+n].
Proof.
 induction n as[|n IH];intro start.
 - cbn[seq app];rewrite Nat.add_0_r;reflexivity.
 - change(start::seq(S start)(S n)=(start::seq(S start)n)++[start+S n]).
   rewrite IH;replace(S start+n)with(start+S n)by lia;reflexivity.
Qed.
Theorem join_contents A(f:nat->list A)n:join A f n=concat(map f(seq 0 n)).
Proof.
 induction n as[|n IH];[reflexivity|];cbn[join];rewrite seq_snoc,map_app,concat_app;cbn[map concat];rewrite app_nil_r,IH;reflexivity.
Qed.
Lemma interval_join A(f:nat->A)a b c:a<=b->b<=c->
 map f(seq a(b-a))++map f(seq b(c-b))=map f(seq a(c-a)).
Proof.
 intros AB BC;replace(c-a)with((b-a)+(c-b))by lia;rewrite seq_app,map_app;replace(a+(b-a))with b by lia;reflexivity.
Qed.
Lemma join_intervals A(f:nat->A)(bounds:nat->nat)n:
 (forall i,bounds i<=bounds(S i))->
 join A(fun i=>map f(seq(bounds i)(bounds(S i)-bounds i)))n=map f(seq(bounds 0)(bounds n-bounds 0)).
Proof.
 intro Mono;assert(Increasing:forall a b,a<=b->bounds a<=bounds b).
 {intros a b AB;induction AB;[lia|pose proof(Mono m);lia]. }
 induction n as[|n IH];[rewrite Nat.sub_diag;reflexivity|].
 cbn[join];rewrite IH;apply interval_join;[apply Increasing;lia|apply Mono].
Qed.
Theorem cut_mono p0 count owners j:0<owners->cut p0 count owners j<=cut p0 count owners(S j).
Proof.
 intro Owners;unfold cut;apply Nat.add_le_mono_l;apply Nat.Div0.div_le_mono;nia.
Qed.
Theorem partition A(f:nat->A)p0 count owners:0<owners->
 join A(fun i=>let ab:=ExportRoundsPageSlices.slice p0 count owners i in map f(seq(fst ab)(snd ab-fst ab)))owners=
 map f(seq p0 count).
Proof.
 intro Owners;change(join A(fun i=>map f(seq(cut p0 count owners i)(cut p0 count owners(S i)-cut p0 count owners i)))owners=map f(seq p0 count)).
 rewrite join_intervals by(intro i;apply cut_mono;exact Owners).
 unfold cut;rewrite Nat.mul_0_l,Nat.Div0.div_0_l,Nat.add_0_r.
 rewrite(Nat.mul_comm owners count),Nat.div_mul by lia;replace(p0+count-p0)with count by lia;reflexivity.
Qed.
Theorem pages_join A default prior s lo hi p0 count owners:0<owners->
 join _ (fun i=>let ab:=ExportRoundsPageSlices.slice p0 count owners i in
   ExportRoundsPageSlices.pagesSlice A default prior s lo hi(fst ab)(snd ab))owners=
 ExportRoundsPageSlices.pagesSlice A default prior s lo hi p0(p0+count).
Proof.
 intro Owners;assert(Entries:forall i,(let ab:=ExportRoundsPageSlices.slice p0 count owners i in
  ExportRoundsPageSlices.pagesSlice A default prior s lo hi(fst ab)(snd ab))=
  (let ab:=ExportRoundsPageSlices.slice p0 count owners i in
  map(ExportRoundsPageBuild.pageOf A default prior s lo hi)(seq(fst ab)(snd ab-fst ab)))).
 {intro i;rewrite ExportRoundsPageSlices.specification;reflexivity. }
 assert(Ext:forall n,join _ (fun i=>let ab:=ExportRoundsPageSlices.slice p0 count owners i in
  ExportRoundsPageSlices.pagesSlice A default prior s lo hi(fst ab)(snd ab))n=
  join _ (fun i=>let ab:=ExportRoundsPageSlices.slice p0 count owners i in
  map(ExportRoundsPageBuild.pageOf A default prior s lo hi)(seq(fst ab)(snd ab-fst ab)))n).
 {intro n;apply join_ext;exact Entries. }
 rewrite Ext,partition by exact Owners;rewrite ExportRoundsPageSlices.specification;replace(p0+count-p0)with count by lia;reflexivity.
Qed.
End ExportRoundsPagePartition.
Print Assumptions ExportRoundsPagePartition.partition.
Print Assumptions ExportRoundsPagePartition.pages_join.
