	.att_syntax
	.text
	.p2align	5
	.global	main
	.type	main, %function
main:
	movq	%rsp, %rax
	leaq	-8(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, (%rsp)
	leaq	glob_data + 57(%rip), %rdi
	call	printf
	movl	$19, %esi
	leaq	glob_data + 38(%rip), %rdi
	call	printf
	movl	$7, %esi
	movl	$20, %edx
	leaq	glob_data + 19(%rip), %rdi
	call	printf
	movl	$20, %esi
	movl	$7, %edx
	movl	$2006, %ecx
	leaq	glob_data + 0(%rip), %rdi
	call	printf
	movl	$0, %eax
	movq	(%rsp), %rsp
	ret
	.data
	.p2align	5
glob_data:
G$birth_fmt:
	.byte	 66, 111, 114, 110,  32, 111, 110,  32,  37, 100,  47,  37, 100,  47,  37, 100
	.byte	 46,  10,   0
G$countdown_fmt:
	.byte	 73, 110,  32,  37, 100,  32, 100,  97, 121, 115,  32,  73,  39, 109,  32,  37
	.byte	100,  10,   0
G$age_fmt:
	.byte	 73,  32,  97, 109,  32,  37, 100,  32, 121, 101,  97, 114, 115,  32, 111, 108
	.byte	100,  10,   0
G$title:
	.byte	 66, 105, 114, 116, 104, 100,  97, 121,  32, 100, 101, 116,  97, 105, 108, 115
	.byte	 46,  10,   0
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
