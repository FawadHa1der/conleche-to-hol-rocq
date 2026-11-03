(* Structural and semantic weakening under the source's fresh annotated variable. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Spine_model;;
open Graded_context;;
open Source_context;;
let SOURCE_FRAME_WEAKEN = prove
 (`!d e. source_frame d e ==> source_frame (SUC d) e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_WSCOPED_MONO THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[LE; LE_REFL]);;
let SOURCE_FRAME_NEW = prove
 (`!d A. source_frame d A ==> source_frame (SUC d) (EFVar d A)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC(ISPECL [`d:num`; `A:kexpr`; `EBVar 0`] SOURCE_FRAME_OPEN) THEN
  ASM_REWRITE_TAC[SOURCE_WSCOPED; SOURCE_BVARBOUND; GSYM ONE; LE_REFL; SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES; MEM; SOURCE_INST1]);;
let SOURCE_READ_NEW = prove
 (`!d A. source_readAt (SUC d) (EFVar d A) = EBVar 0`,
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; ADD_CLAUSES; SUC_SUB1; SUB_REFL]);;
let SOURCE_READ_WEAKEN = prove
 (`!d e. source_frame d e ==> source_readAt (SUC d) e = liftN 1 0 (source_readAt d e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_READ_NEXT THEN ASM_MESON_TAC[SOURCE_FRAME; SOURCE_WSCOPED_RANGE]);;
let SOURCE_INTERP_WEAKEN = prove
 (`!S cval env phi d e rho x. source_frame d e ==>
    interp S cval env (source_readAt (SUC d) e) phi (vpush x rho) = interp S cval env (source_readAt d e) phi rho`,
  SIMP_TAC[SOURCE_READ_WEAKEN; INTERP_LIFTN; SOURCE_SHIFTE_PUSH_FUN]);;
let SOURCE_GRADED_WEAKEN = prove
 (`!S cval env phi d e rho x. source_frame d e ==>
    (GradedDenoted S cval env (source_readAt (SUC d) e) phi (vpush x rho) <=> GradedDenoted S cval env (source_readAt d e) phi rho)`,
  SIMP_TAC[SOURCE_READ_WEAKEN; GRADED_LIFTN; SOURCE_SHIFTE_PUSH_FUN]);;
let source_binder_theorems = [
  "SOURCE_FRAME_WEAKEN",SOURCE_FRAME_WEAKEN; "SOURCE_FRAME_NEW",SOURCE_FRAME_NEW;
  "SOURCE_READ_NEW",SOURCE_READ_NEW; "SOURCE_READ_WEAKEN",SOURCE_READ_WEAKEN;
  "SOURCE_INTERP_WEAKEN",SOURCE_INTERP_WEAKEN; "SOURCE_GRADED_WEAKEN",SOURCE_GRADED_WEAKEN
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE BINDER VERIFIED] %s\n%!" name) source_binder_theorems;;
