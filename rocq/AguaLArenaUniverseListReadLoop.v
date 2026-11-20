(** The real ls_push scan computes exactly the physical list metadata fold,
    including zero-length lists, with no supplied execution of a child reader. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaUniverseListReadCode
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListReadStep.
Import X64Words AguaL AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadModel AguaLArenaUniverseListReadStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListReadLoop.
Local Opaque U W.
Theorem universe_list_read_loop p table fuel s r final:
 exec p fuel(universeListReadLoop table)s=Ok(r,final)->
 r=Normal /\heap final=heap s /\locals final 7=universeListParamAt table s /\
 (forall j,(j<7)%nat->locals final j=locals s j).
Proof.
 revert s r final;induction fuel as[|fuel IH];intros s r final Run;[discriminate|].
 change(step p(exec p fuel)(universeListReadLoop table)s=Ok(r,final))in Run.
 unfold universeListReadLoop in Run;cbn[step evalC evalCmp evalE bind]in Run.
 destruct(U(locals s 12)<?U(locals s 2))eqn:Guard;cbn[bind]in Run.
 - destruct(step p(exec p fuel)(universeListReadStep table)s)as[[sig mid]|err]eqn:Body;cbn[bind]in Run;[|discriminate].
   destruct(universe_list_read_step p fuel table s sig mid Body)as[Signal[Memory[Value[Next Frame]]]].
   subst sig;change(exec p fuel(universeListReadLoop table)mid=Ok(r,final))in Run.
   destruct(IH mid r final Run)as[Signal[Memory'[Value' Frame']]].
   split;[exact Signal|split;[now rewrite Memory',Memory|split]].
   + rewrite Value';unfold universeListParamAt;rewrite Memory,Value,Next,(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)).
     rewrite(universe_list_param_equation table(heap s)(locals s 1)(locals s 2)(locals s 12)(locals s 7)),Guard;reflexivity.
   + intros j J;rewrite Frame',Frame by exact J;reflexivity.
 - injection Run as Signal State;subst r final;split;[reflexivity|split;[reflexivity|split;[|auto]]].
   unfold universeListParamAt;rewrite universe_list_param_equation,Guard;reflexivity.
Qed.
Theorem universe_list_read_prefix p table fuel s r final:
 step p(exec p fuel)(universeListReadPrefix table)s=Ok(r,final)->
 r=Normal /\heap final=heap s /\locals final 7=universeListParam table(heap s)(locals s 1)(locals s 2) /\
 (forall j,(j<7)%nat->locals final j=locals s j).
Proof.
 cbn[universeListReadPrefix step evalE bind];intro Run.
 destruct(universe_list_read_loop p table(Datatypes.S fuel)(setLoc(setLoc s 7(W 0))12(W 0))r final Run)
 as[Signal[Memory[Value Frame]]].
 split;[exact Signal|split;[exact Memory|split;[exact Value|]]].
 intros j J;rewrite Frame by exact J;cbn[setLoc locals].
 assert(E12:Nat.eqb j 12=false)by(apply Nat.eqb_neq;lia).
 assert(E7:Nat.eqb j 7=false)by(apply Nat.eqb_neq;lia).
 rewrite E12,E7;reflexivity.
Qed.
Theorem universe_list_read_then p table fuel tail s r final:
 step p(exec p fuel)(Seq(universeListReadPrefix table)tail)s=Ok(r,final)->
 exists mid,heap mid=heap s /\locals mid 7=universeListParam table(heap s)(locals s 1)(locals s 2) /\
 (forall j,(j<7)%nat->locals mid j=locals s j) /\step p(exec p fuel)tail mid=Ok(r,final).
Proof.
 cbn[step];destruct(step p(exec p fuel)(universeListReadPrefix table)s)as[[sig mid]|err]eqn:Read;cbn[bind];[|discriminate].
 destruct(universe_list_read_prefix p table fuel s sig mid Read)as[Signal[Memory[Value Frame]]];subst sig.
 cbn[bind];intro Tail;exists mid;exact(conj Memory(conj Value(conj Frame Tail))).
Qed.
End AguaLArenaUniverseListReadLoop.
Print Assumptions AguaLArenaUniverseListReadLoop.universe_list_read_then.
