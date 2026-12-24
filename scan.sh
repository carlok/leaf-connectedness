#!/bin/sh
# usage: scan.sh MODE N PARTS JOBS   (MODE h|hmax|g). Logs to runs/scan_MODE_N/.
set -eu
cd "$(dirname "$0")"
M=$1 N=$2 P=$3 J=$4; D=runs/scan_${M}_$N; mkdir -p "$D"
case $M in g) F="-c -d4";; *) F="-C";; esac
export M N P D F
seq 0 $((P-1)) | xargs -P "$J" -I{} sh -c '[ -s $D/{}.ok ] || { third_party/nauty2_9_3/geng -q $F $N {}/$P | target/release/scan $M > $D/{}.tmp && mv $D/{}.tmp $D/{}.ok; }'
cat "$D"/*.ok | awk -v p="$P" '/^FOUND/{print} /^SUM/{k++; for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]~/^(total|passed|hard|found)$/) s[a[1]]+=a[2]; if(a[1]=="unleafable"){m=split(a[2],b,","); for(j=1;j<=m;j++){split(b[j],c,":"); if(b[j]!="") h[c[1]]+=c[2]}}}} END{printf "parts=%d/%d total=%d passed=%d hard=%d found=%d unleafable=",k,p,s["total"],s["passed"],s["hard"],s["found"]; for(i=0;i<33;i++) if(i in h) printf "%d:%d ",i,h[i]; print ""}'
