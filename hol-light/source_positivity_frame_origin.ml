(* Inverting an extracted frame recovers its actual mutual-group growth,
   constructor traversal, inferred key, and constructor derivation. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
let SOURCE_POS_FRAME_ORIGIN = prove
 (`!r env ctx prog us ds grp ts.
   source_posDeriv r env ctx(SourcePosFrame prog us ds grp)ts ==>
   ?n cty cs ty.
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
    source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\
    source_call_infer r env(source_hiAt ctx(LENGTH prog))
      (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds)=INR ty /\
    source_posDeriv r env ctx(SourcePosCtors(source_posGroupStack ctx prog us ds grp)
     (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs)ts`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[SOURCE_POS_DERIV_CASES] THEN
  REWRITE_TAC[distinctness "source_pos_judgement";injectivity "source_pos_judgement"] THEN MESON_TAC[]);;
let source_positivity_frame_origin_theorems=["SOURCE_POS_FRAME_ORIGIN",SOURCE_POS_FRAME_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FRAME ORIGIN VERIFIED] %s\n%!" name)source_positivity_frame_origin_theorems;;
