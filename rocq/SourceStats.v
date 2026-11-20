(** Pure timing accumulation and rendering from pinned Driver/Stats.lean.
    Statistics retain their actual top-five insertion order, saturating
    time differences, worker/helper denominator and last-start tail. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanDecimalRender.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStats.
Definition Text:=list nat.
Definition text:=ScanTypes.bytes.
Definition digits:=ScanDecimalRender.digits.
Definition statsTopN:=5.
Record WStats:=mkWStats{n:nat;busy:nat;top:list(nat*nat);lastK:nat;lastStart:nat;lastEnd:nat}.
Definition empty:=mkWStats 0 0[]0 0 0.
Fixpoint insertionPos d(xs:list(nat*nat)):=match xs with
 |[]=>0|(duration,_)::rest=>if duration<?d then 0 else S(insertionPos d rest)end.
Definition insertTop(xs:list(nat*nat))d k:=let pos:=insertionPos d xs in
 if statsTopN<=?pos then xs else firstn statsTopN(firstn pos xs++[(d,k)]++skipn pos xs).
Definition add(s:WStats)k t0 t1:=let d:=t1-t0 in
 let slowest:=if (List.length(top s)<?statsTopN)||(fst(last(top s)(0,0))<?d)
   then insertTop(top s)d k else top s in
 mkWStats(S(n s))(busy s+d)slowest k t0 t1.
Record PoolRep:=mkPoolRep{name:Text;workers:nat;helper:option Text;tStart:nat;tEnd:nat;stats:list WStats}.
Definition nsSecs ns:=let ms:=ns/1000000 in let f:=digits(ms mod 1000)in
 digits(ms/1000)++text("."%string)++repeat 48(3-List.length f)++f++text("s"%string).
Definition pct a b:=if b=?0 then text("-"%string)else let p:=a*1000/b in
 digits(p/10)++text("."%string)++digits(p mod 10)++text("%"%string).
Definition mergeTop acc(s:WStats):=fold_left(fun acc pair=>insertTop acc(fst pair)(snd pair))(top s)acc.
Definition poolTop(r:PoolRep):=fold_left mergeTop(stats r)[].
Definition records(r:PoolRep):=fold_left(fun acc s=>acc+n s)(stats r)0.
Definition busyTime(r:PoolRep):=fold_left(fun acc s=>acc+busy s)(stats r)0.
Definition threads(r:PoolRep):=workers r+match helper r with None=>0|Some _=>1 end.
Definition lastStartTime(r:PoolRep):=fold_left(fun acc s=>if 0<?n s then Nat.max acc(lastStart s)else acc)(stats r)(tStart r).
Definition liveAt(r:PoolRep)tc:=filter(fun s=>(0<?n s)&&(tc<?lastEnd s))(stats r).
Definition line(r:PoolRep):Text:=
 let wall:=tEnd r-tStart r in let count:=records r in let base:=
 name r++text(": "%string)++nsSecs wall++text(" wall, "%string)++digits(workers r)++
 text(" worker"%string)++(if workers r=?1 then[]else text("s"%string))++
 (match helper r with None=>[]|Some h=>text(" + "%string)++h end)++
 text(", "%string)++digits count++text(" records, busy "%string)++nsSecs(busyTime r)++
 text(" ("%string)++pct(busyTime r)(threads r*wall)++text(")"%string)in
 if (workers r<=?1)||(count=?0)then base else
 let tc:=lastStartTime r in let live:=liveAt r tc in
 let inTail:=fold_left(fun acc s=>acc+(lastEnd s-tc))live 0 in
 let tail:=tEnd r-Nat.min(tEnd r)tc in
 base++text("; tail "%string)++nsSecs tail++text(" after the last start, "%string)++
 digits(List.length live)++text(" busy then, "%string)++nsSecs inTail++
 text(" worker-time in it ("%string)++pct inTail(threads r*tail)++text(")"%string).
Fixpoint intercalate(separator:Text)(items:list Text):Text:=match items with
 |[]=>[]|item::rest=>item++match rest with []=>[]|_=>separator++intercalate separator rest end end.
Definition topLine(r:PoolRep)(what:Text)(label:nat->Text):=
 text("slowest "%string)++what++text(": "%string)++
 intercalate(text("; "%string))(map(fun pair=>nsSecs(fst pair)++text(" "%string)++label(snd pair))(poolTop r)).
Theorem insert_bounded xs d k:List.length xs<=statsTopN->List.length(insertTop xs d k)<=statsTopN.
Proof. intro Bound;unfold insertTop;destruct(statsTopN<=?insertionPos d xs);[exact Bound|rewrite firstn_length;lia]. Qed.
Theorem add_bounded s k t0 t1:List.length(top s)<=statsTopN->List.length(top(add s k t0 t1))<=statsTopN.
Proof.
 intro Bound;unfold add;cbn[top];destruct((List.length(top s)<?statsTopN)||(fst(last(top s)(0,0))<?t1-t0));
 [apply insert_bounded|];exact Bound.
Qed.
Theorem add_count s k t0 t1:n(add s k t0 t1)=S(n s) /\ busy(add s k t0 t1)=busy s+(t1-t0).
Proof. split;reflexivity. Qed.
Lemma fold_bound A(f:list(nat*nat)->A->list(nat*nat)):
 (forall acc item,List.length acc<=statsTopN->List.length(f acc item)<=statsTopN)->
 forall items acc,List.length acc<=statsTopN->List.length(fold_left f items acc)<=statsTopN.
Proof. intros Keep items;induction items;intros acc Bound;cbn[fold_left];[exact Bound|apply IHitems;apply Keep;exact Bound]. Qed.
Theorem pool_bounded r:List.length(poolTop r)<=statsTopN.
Proof.
 unfold poolTop;apply fold_bound;[|cbn;unfold statsTopN;lia].
 intros acc worker Bound;unfold mergeTop;apply fold_bound;[intros;apply insert_bounded;assumption|exact Bound].
Qed.
End SourceStats.
Print Assumptions SourceStats.add_count.
Print Assumptions SourceStats.pool_bounded.
